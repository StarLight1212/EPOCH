"""Secret-isolating, budgeted OpenAI-compatible proxy for external baselines."""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
import json
import os
from pathlib import Path
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from threading import Condition, Lock, Thread
import time
from typing import Callable

from epoch.infrastructure.journal import TransportJournal
from epoch.infrastructure.transport import (
    CredentialAwareTransportPolicy,
    CredentialResilientTransportPolicy,
    EndToEndTransportPolicy,
    TransportPolicyType,
    TransportRequestTrace,
)
from epoch.infrastructure.upstream import ProxyTransportResponse, upstream_transport

@dataclass(frozen=True)
class ProxyBudget:
    transport_attempts: int
    semantic_responses: int
    prompt_tokens: int
    completion_tokens: int

    def __post_init__(self) -> None:
        for name in (
            "transport_attempts",
            "semantic_responses",
            "prompt_tokens",
            "completion_tokens",
        ):
            value = getattr(self, name)
            if not isinstance(value, int) or isinstance(value, bool) or value <= 0:
                raise ValueError(f"{name} must be positive")

@dataclass(frozen=True)
class ProxyForwardResponse:
    status: int
    body: bytes

@dataclass(frozen=True)
class ProxyDeliverySnapshot:
    accepted_requests: int
    active_requests: int
    delivered_responses: int
    disconnected_requests: int

class _ProxyDeliveryState:
    def __init__(self) -> None:
        self.condition = Condition()
        self.accepting = True
        self.accepted_requests = 0
        self.active_requests = 0
        self.delivered_responses = 0
        self.disconnected_requests = 0

    def begin(self) -> bool:
        with self.condition:
            if not self.accepting:
                return False
            self.accepted_requests += 1
            self.active_requests += 1
            return True

    def finish(self, *, delivered: bool, disconnected: bool) -> None:
        with self.condition:
            if self.active_requests <= 0:
                raise RuntimeError("proxy delivery state underflow")
            self.active_requests -= 1
            if delivered:
                self.delivered_responses += 1
            elif disconnected:
                self.disconnected_requests += 1
            else:
                self.disconnected_requests += 1
            self.condition.notify_all()

    def stop_accepting(self) -> None:
        with self.condition:
            self.accepting = False
            self.condition.notify_all()

    def drain(self, timeout: float) -> bool:
        deadline = time.monotonic() + timeout
        with self.condition:
            while self.active_requests:
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    return False
                self.condition.wait(timeout=remaining)
            return True

    def snapshot(self) -> ProxyDeliverySnapshot:
        with self.condition:
            return ProxyDeliverySnapshot(
                self.accepted_requests,
                self.active_requests,
                self.delivered_responses,
                self.disconnected_requests,
            )

Transport = Callable[[dict, str], ProxyTransportResponse]

def _error(status: int, code: str) -> ProxyForwardResponse:
    body = json.dumps(
        {"error": {"message": code.replace("_", " "), "type": "epoch_proxy", "code": code}},
        sort_keys=True,
        separators=(",", ":"),
    ).encode("utf-8")
    return ProxyForwardResponse(status, body)

class ProxyBroker:
    def __init__(
        self,
        *,
        keys: tuple[str, ...],
        budget: ProxyBudget,
        transport: Transport,
        model: str = "DeepSeek-V4-Flash",
        max_output_tokens: int = 4096,
        on_semantic_response: Callable[[], None] | None = None,
        retry_policy: TransportPolicyType | None = None,
        credential_slots: tuple[int, ...] | None = None,
        journal: TransportJournal | None = None,
        clock: Callable[[], float] = time.monotonic,
        sleeper: Callable[[float], None] = time.sleep,
    ):
        clean = tuple(dict.fromkeys(key.strip() for key in keys if key.strip()))
        if not clean:
            raise ValueError("proxy requires at least one non-empty parent credential")
        if not isinstance(max_output_tokens, int) or max_output_tokens <= 0:
            raise ValueError("max_output_tokens must be positive")
        slots = (
            tuple(range(1, len(clean) + 1))
            if credential_slots is None
            else tuple(credential_slots)
        )
        if (
            len(slots) != len(clean)
            or len(set(slots)) != len(slots)
            or any(
                not isinstance(slot, int)
                or isinstance(slot, bool)
                or slot <= 0
                for slot in slots
            )
        ):
            raise ValueError("credential slots must match proxy keys")
        if journal is not None and not isinstance(journal, TransportJournal):
            raise ValueError("proxy journal has invalid type")
        self.__keys = clean
        self._credential_slots = slots
        self.budget = budget
        self.transport = transport
        self.model = model
        self.max_output_tokens = max_output_tokens
        self._on_semantic_response = on_semantic_response
        self._retry_policy = retry_policy
        self._journal = journal
        self._transport_attempt_floor = (
            journal.epoch_accounting_summary()["reservations"]
            if journal is not None
            else 0
        )
        self._clock = clock
        self._sleeper = sleeper
        self._semantic_callback_fired = False
        self._key_index = 0
        self._quarantined_key_indices: set[int] = set()
        self._transport_attempts = 0
        self._semantic_responses = 0
        self._prompt_tokens = 0
        self._completion_tokens = 0
        self._usage_complete = True
        self._statuses: Counter[str] = Counter()
        self._stop_reason: str | None = None
        self._budget_rejections = 0
        self._request_traces: list[TransportRequestTrace] = []
        self._request_count = 0

    def _cumulative_transport_attempts(self) -> int:
        return max(self._transport_attempts, self._transport_attempt_floor)

    @property
    def request_traces(self) -> tuple[TransportRequestTrace, ...]:
        return tuple(self._request_traces)

    def _record_trace(
        self,
        started: float,
        statuses: list[int],
        *,
        semantic_response: bool,
        terminal_reason: str | None,
    ) -> None:
        if self._retry_policy is None or not statuses:
            return
        duration_ms = max(0, int((self._clock() - started) * 1000))
        self._request_traces.append(
            TransportRequestTrace(
                len(self._request_traces) + 1,
                len(statuses),
                tuple(statuses),
                duration_ms,
                semantic_response,
                terminal_reason,
            )
        )

    def _budget_error(self) -> ProxyForwardResponse | None:
        reason = None
        if self._semantic_responses >= self.budget.semantic_responses:
            reason = "semantic_budget_exceeded"
        elif self._cumulative_transport_attempts() >= self.budget.transport_attempts:
            reason = "transport_budget_exceeded"
        elif self._prompt_tokens >= self.budget.prompt_tokens:
            reason = "prompt_token_budget_exceeded"
        elif self._completion_tokens >= self.budget.completion_tokens:
            reason = "completion_token_budget_exceeded"
        if reason is None:
            return None
        self._stop_reason = reason
        self._budget_rejections += 1
        # A retryable 429 makes some official baselines back off forever after
        # the fixed budget is exhausted. A sanitized 400 is a terminal parent
        # budget signal and cannot trigger another upstream transport.
        return _error(400, reason)

    def _dispatch(
        self,
        payload: dict,
        key: str,
        selected_index: int,
        attempt_ordinal: int,
    ) -> ProxyTransportResponse:
        if self._journal is None:
            return self.transport(payload, key)
        return self._journal.dispatch(
            request_ordinal=self._request_count,
            attempt_ordinal=attempt_ordinal,
            request=payload,
            credential_slot=self._credential_slots[selected_index],
            model=self.model,
            max_output_tokens=payload["max_tokens"],
            upstream=lambda: self.transport(payload, key),
        )

    def forward(self, body: bytes) -> ProxyForwardResponse:
        stopped = self._budget_error()
        if stopped is not None:
            return stopped
        try:
            payload = json.loads(body)
        except (UnicodeDecodeError, json.JSONDecodeError):
            return _error(400, "invalid_json")
        if not isinstance(payload, dict) or not isinstance(payload.get("messages"), list):
            return _error(400, "invalid_chat_request")
        payload = dict(payload)
        payload["model"] = self.model
        payload["thinking"] = {"type": "disabled"}
        payload["enable_thinking"] = False
        payload["reasoning_effort"] = "none"
        requested = payload.get("max_tokens", payload.get("max_completion_tokens", self.max_output_tokens))
        if not isinstance(requested, int) or requested <= 0:
            requested = self.max_output_tokens
        remaining = self.budget.completion_tokens - self._completion_tokens
        payload["max_tokens"] = min(requested, self.max_output_tokens, remaining)
        payload.pop("max_completion_tokens", None)
        self._request_count += 1

        response: ProxyTransportResponse | None = None
        started = self._clock()
        statuses: list[int] = []
        if isinstance(
            self._retry_policy,
            (CredentialResilientTransportPolicy, EndToEndTransportPolicy),
        ):
            transient_failures = 0
            credential_limit = min(
                len(self.__keys), self._retry_policy.credential_slots
            )
            while True:
                if self._cumulative_transport_attempts() >= self.budget.transport_attempts:
                    self._stop_reason = "transport_budget_exceeded"
                    self._record_trace(
                        started,
                        statuses,
                        semantic_response=False,
                        terminal_reason=self._stop_reason,
                    )
                    return _error(400, self._stop_reason)

                selected_index = None
                for offset in range(credential_limit):
                    candidate = (self._key_index + offset) % credential_limit
                    if candidate not in self._quarantined_key_indices:
                        selected_index = candidate
                        break
                if selected_index is None:
                    self._stop_reason = "credential_pool_exhausted"
                    self._record_trace(
                        started,
                        statuses,
                        semantic_response=False,
                        terminal_reason=self._stop_reason,
                    )
                    return _error(400, self._stop_reason)

                self._key_index = (selected_index + 1) % credential_limit
                key = self.__keys[selected_index]
                self._transport_attempts += 1
                response = self._dispatch(
                    payload, key, selected_index, len(statuses) + 1
                )
                statuses.append(response.status)
                self._statuses[str(response.status)] += 1
                if response.status == 200:
                    break
                if response.status in {401, 403}:
                    self._quarantined_key_indices.add(selected_index)
                    continue
                if response.status in self._retry_policy.retryable_statuses:
                    transient_failures += 1
                    if (
                        transient_failures
                        >= self._retry_policy.transient_attempts_per_request
                    ):
                        self._stop_reason = "transient_retry_exhausted"
                        self._record_trace(
                            started,
                            statuses,
                            semantic_response=False,
                            terminal_reason=self._stop_reason,
                        )
                        return _error(400, self._stop_reason)
                    self._sleeper(
                        self._retry_policy.transient_backoff_ms[
                            transient_failures - 1
                        ]
                        / 1000
                    )
                    continue
                break
        elif isinstance(self._retry_policy, CredentialAwareTransportPolicy):
            tried_indices: set[int] = set()
            transient_failures = 0
            while len(tried_indices) < self._retry_policy.credential_slots:
                if self._cumulative_transport_attempts() >= self.budget.transport_attempts:
                    self._stop_reason = "transport_budget_exceeded"
                    self._record_trace(
                        started,
                        statuses,
                        semantic_response=False,
                        terminal_reason=self._stop_reason,
                    )
                    return _error(400, self._stop_reason)

                selected_index = None
                for offset in range(len(self.__keys)):
                    candidate = (self._key_index + offset) % len(self.__keys)
                    if (
                        candidate not in tried_indices
                        and candidate not in self._quarantined_key_indices
                    ):
                        selected_index = candidate
                        break
                if selected_index is None:
                    self._stop_reason = "credential_pool_exhausted"
                    self._record_trace(
                        started,
                        statuses,
                        semantic_response=False,
                        terminal_reason=self._stop_reason,
                    )
                    return _error(400, self._stop_reason)

                tried_indices.add(selected_index)
                self._key_index = (selected_index + 1) % len(self.__keys)
                key = self.__keys[selected_index]
                self._transport_attempts += 1
                response = self._dispatch(
                    payload, key, selected_index, len(statuses) + 1
                )
                statuses.append(response.status)
                self._statuses[str(response.status)] += 1
                if response.status == 200:
                    break
                if response.status in {401, 403}:
                    self._quarantined_key_indices.add(selected_index)
                    continue
                if response.status in self._retry_policy.retryable_statuses:
                    transient_failures += 1
                    if (
                        transient_failures
                        >= self._retry_policy.transient_attempts_per_request
                    ):
                        self._stop_reason = "transient_retry_exhausted"
                        self._record_trace(
                            started,
                            statuses,
                            semantic_response=False,
                            terminal_reason=self._stop_reason,
                        )
                        return _error(400, self._stop_reason)
                    continue
                break
            else:
                self._stop_reason = "credential_pool_exhausted"
                self._record_trace(
                    started,
                    statuses,
                    semantic_response=False,
                    terminal_reason=self._stop_reason,
                )
                return _error(400, self._stop_reason)

            if response is not None and response.status in {401, 403}:
                self._stop_reason = "credential_pool_exhausted"
                self._record_trace(
                    started,
                    statuses,
                    semantic_response=False,
                    terminal_reason=self._stop_reason,
                )
                return _error(400, self._stop_reason)

        else:
            response = self._forward_legacy_transport(payload, started, statuses)
            if isinstance(response, ProxyForwardResponse):
                return response

        if response is None:
            return _error(502, "upstream_unavailable")
        if response.status != 200:
            self._record_trace(
                started,
                statuses,
                semantic_response=False,
                terminal_reason=f"upstream_http_{response.status}",
            )
            # Never copy an upstream error body into child logs; it may echo a request.
            return _error(response.status, f"upstream_http_{response.status}")

        # A per-request transient exhaustion is retained in request_traces, but
        # must not poison the whole cell after a later semantic response proves
        # that transport recovered.  Hard global budget/credential stops remain.
        if self._stop_reason == "transient_retry_exhausted":
            self._stop_reason = None
        self._semantic_responses += 1
        try:
            envelope = json.loads(response.body)
            usage = envelope.get("usage")
            if not isinstance(usage, dict):
                self._usage_complete = False
            else:
                self._prompt_tokens += int(usage.get("prompt_tokens", 0))
                self._completion_tokens += int(usage.get("completion_tokens", 0))
        except (UnicodeDecodeError, json.JSONDecodeError, TypeError, ValueError):
            self._usage_complete = False
        if (
            self._on_semantic_response is not None
            and not self._semantic_callback_fired
        ):
            self._semantic_callback_fired = True
            try:
                self._on_semantic_response()
            except Exception:
                self._usage_complete = False
                self._record_trace(
                    started,
                    statuses,
                    semantic_response=True,
                    terminal_reason="semantic_callback_failed",
                )
                return _error(500, "semantic_callback_failed")
        self._record_trace(
            started,
            statuses,
            semantic_response=True,
            terminal_reason=None,
        )
        return ProxyForwardResponse(200, response.body)

    def _forward_legacy_transport(
        self,
        payload: dict,
        started: float,
        statuses: list[int],
    ) -> ProxyTransportResponse | ProxyForwardResponse:
        response: ProxyTransportResponse | None = None
        attempts = (
            len(self.__keys)
            if self._retry_policy is None
            else self._retry_policy.attempts_per_request
        )
        for attempt in range(attempts):
            if self._cumulative_transport_attempts() >= self.budget.transport_attempts:
                self._record_trace(
                    started,
                    statuses,
                    semantic_response=False,
                    terminal_reason="transport_budget_exceeded",
                )
                return _error(429, "transport_budget_exceeded")
            key = self.__keys[self._key_index]
            self._transport_attempts += 1
            response = self._dispatch(
                payload, key, self._key_index, len(statuses) + 1
            )
            statuses.append(response.status)
            self._statuses[str(response.status)] += 1
            retryable = response.status in {401, 403} or (
                self._retry_policy is not None
                and response.status in self._retry_policy.retryable_statuses
            )
            if retryable and attempt + 1 < attempts:
                self._key_index = (self._key_index + 1) % len(self.__keys)
                continue
            break
        if response is None:
            return _error(502, "upstream_unavailable")
        if response.status != 200:
            if self._retry_policy is not None and (
                response.status in {401, 403}
                or response.status in self._retry_policy.retryable_statuses
            ):
                self._stop_reason = "transient_retry_exhausted"
                self._record_trace(
                    started,
                    statuses,
                    semantic_response=False,
                    terminal_reason=self._stop_reason,
                )
                return _error(400, self._stop_reason)
        return response

    def snapshot(self) -> dict:
        return {
            "format": "epoch-autoresearch-proxy-usage",
            "version": 1,
            "model": self.model,
            "transport_attempts": self._cumulative_transport_attempts(),
            "semantic_responses": self._semantic_responses,
            "prompt_tokens": self._prompt_tokens,
            "completion_tokens": self._completion_tokens,
            "usage_complete": self._usage_complete,
            "stop_reason": self._stop_reason,
            "budget_rejections": self._budget_rejections,
            "budget_valid": (
                self._cumulative_transport_attempts() <= self.budget.transport_attempts
                and self._semantic_responses <= self.budget.semantic_responses
                and self._prompt_tokens <= self.budget.prompt_tokens
                and self._completion_tokens <= self.budget.completion_tokens
            ),
            "statuses": dict(sorted(self._statuses.items())),
        }

def load_proxy_keys() -> tuple[str, ...]:
    if os.environ.get("ANTCHAT_API_KEY"):
        candidates = (os.environ["ANTCHAT_API_KEY"],)
    elif os.environ.get("EPOCH_KEY_FILE"):
        candidates = tuple(
            Path(os.environ["EPOCH_KEY_FILE"]).read_text(encoding="utf-8").splitlines()
        )
    else:
        raise ValueError("runtime proxy credentials are unavailable")
    keys = tuple(dict.fromkeys(value.strip() for value in candidates if value.strip()))
    if not keys:
        raise ValueError("runtime proxy credentials are empty")
    return keys

class LocalOpenAIProxy:
    def __init__(self, broker: ProxyBroker):
        self.broker = broker
        broker_ref = broker
        delivery = _ProxyDeliveryState()
        internal_errors: list[str] = []
        internal_error_lock = Lock()

        def send(handler, status: int, body: bytes) -> None:
            handler.send_response(status)
            handler.send_header("Content-Type", "application/json")
            handler.send_header("Content-Length", str(len(body)))
            handler.end_headers()
            if body:
                handler.wfile.write(body)
            handler.wfile.flush()

        class Handler(BaseHTTPRequestHandler):
            def do_POST(self):
                if not self.path.rstrip("/").endswith("/chat/completions"):
                    self.send_error(404)
                    return
                try:
                    length = int(self.headers.get("Content-Length", "0"))
                except ValueError:
                    self.send_error(400)
                    return
                if length <= 0 or length > 16 * 1024 * 1024:
                    self.send_error(400)
                    return
                body = self.rfile.read(length)
                if not delivery.begin():
                    try:
                        send(self, 503, b"")
                    except (BrokenPipeError, ConnectionResetError, OSError):
                        pass
                    return
                delivered = False
                disconnected = False
                try:
                    try:
                        result = broker_ref.forward(body)
                    except Exception as error:
                        with internal_error_lock:
                            internal_errors.append(type(error).__name__)
                        result = _error(500, "local_proxy_failure")
                    send(self, result.status, result.body)
                    delivered = True
                except (BrokenPipeError, ConnectionResetError, OSError):
                    disconnected = True
                finally:
                    delivery.finish(
                        delivered=delivered,
                        disconnected=disconnected,
                    )

            def log_message(self, format, *args):
                return

        self._server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        self._thread = Thread(target=self._server.serve_forever, daemon=True)
        self._delivery = delivery
        self._internal_errors = internal_errors
        self._internal_error_lock = internal_error_lock

    @property
    def base_url(self) -> str:
        return f"http://127.0.0.1:{self._server.server_address[1]}/v1"

    @property
    def chat_completions_url(self) -> str:
        return self.base_url + "/chat/completions"

    def child_environment(self) -> dict[str, str]:
        return {
            "OPENAI_API_KEY": "dummy-local-proxy-key",
            "OPENAI_BASE_URL": self.base_url,
            "OPENAI_API_BASE": self.base_url,
        }

    def stop_accepting(self) -> None:
        self._delivery.stop_accepting()

    def drain(self, timeout: float) -> bool:
        if (
            not isinstance(timeout, (int, float))
            or isinstance(timeout, bool)
            or timeout < 0
        ):
            raise ValueError("proxy drain timeout must be non-negative")
        return self._delivery.drain(float(timeout))

    def delivery_snapshot(self) -> ProxyDeliverySnapshot:
        return self._delivery.snapshot()

    def internal_error_classes(self) -> tuple[str, ...]:
        with self._internal_error_lock:
            return tuple(self._internal_errors)

    def __enter__(self) -> "LocalOpenAIProxy":
        self._thread.start()
        return self

    def __exit__(self, exc_type, exc_value, traceback) -> None:
        self.stop_accepting()
        self._server.shutdown()
        self._server.server_close()
        self._thread.join(timeout=2)
