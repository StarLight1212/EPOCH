"""Immutable transport envelopes for matched AutoResearch benchmarks."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Mapping

from epoch.core.canonical import content_id

@dataclass(frozen=True)
class TransportPolicy:
    format: str
    version: int
    attempt_timeout_ms: int
    attempts_per_request: int
    transport_attempts: int
    semantic_responses: int
    retryable_statuses: tuple[int, ...]
    finalization_reserve_ms: int
    cell_wall_ms: int

    def __post_init__(self) -> None:
        if self.format != "epoch-transport-policy" or self.version != 1:
            raise ValueError("expected epoch-transport-policy version 1")
        for name in (
            "attempt_timeout_ms",
            "attempts_per_request",
            "transport_attempts",
            "semantic_responses",
            "finalization_reserve_ms",
            "cell_wall_ms",
        ):
            value = getattr(self, name)
            if not isinstance(value, int) or isinstance(value, bool) or value <= 0:
                raise ValueError(f"transport policy {name} must be positive")
        if self.attempts_per_request > self.transport_attempts:
            raise ValueError("transport policy request attempts exceed cell attempts")
        if (
            not self.retryable_statuses
            or len(set(self.retryable_statuses)) != len(self.retryable_statuses)
            or any(
                not isinstance(status, int)
                or isinstance(status, bool)
                or status < 400
                or status > 599
                for status in self.retryable_statuses
            )
        ):
            raise ValueError("transport policy retryable statuses are invalid")
        if self.cell_wall_ms != (
            self.transport_attempts * self.attempt_timeout_ms
            + self.finalization_reserve_ms
        ):
            raise ValueError("transport policy wall envelope is inconsistent")

    @property
    def policy_hash(self) -> str:
        return content_id(self)

@dataclass(frozen=True)
class CredentialAwareTransportPolicy:
    format: str
    version: int
    attempt_timeout_ms: int
    transient_attempts_per_request: int
    credential_slots: int
    transport_attempts: int
    semantic_responses: int
    retryable_statuses: tuple[int, ...]
    finalization_reserve_ms: int
    cell_wall_ms: int

    def __post_init__(self) -> None:
        if self.format != "epoch-transport-policy" or self.version != 2:
            raise ValueError("expected epoch-transport-policy version 2")
        for name in (
            "attempt_timeout_ms",
            "transient_attempts_per_request",
            "credential_slots",
            "transport_attempts",
            "semantic_responses",
            "finalization_reserve_ms",
            "cell_wall_ms",
        ):
            value = getattr(self, name)
            if not isinstance(value, int) or isinstance(value, bool) or value <= 0:
                raise ValueError(f"transport policy {name} must be positive")
        if self.transient_attempts_per_request > self.transport_attempts:
            raise ValueError("transport policy transient attempts exceed cell attempts")
        if self.credential_slots > self.transport_attempts:
            raise ValueError("transport policy credential slots exceed cell attempts")
        if (
            not self.retryable_statuses
            or len(set(self.retryable_statuses)) != len(self.retryable_statuses)
            or any(
                not isinstance(status, int)
                or isinstance(status, bool)
                or status < 400
                or status > 599
                for status in self.retryable_statuses
            )
        ):
            raise ValueError("transport policy retryable statuses are invalid")
        if 401 in self.retryable_statuses or 403 in self.retryable_statuses:
            raise ValueError("credential failures must not consume transient attempts")
        if self.cell_wall_ms != (
            self.transport_attempts * self.attempt_timeout_ms
            + self.finalization_reserve_ms
        ):
            raise ValueError("transport policy wall envelope is inconsistent")

    @property
    def policy_hash(self) -> str:
        return content_id(self)

@dataclass(frozen=True)
class CredentialResilientTransportPolicy:
    format: str
    version: int
    attempt_timeout_ms: int
    transient_attempts_per_request: int
    credential_slots: int
    transport_attempts: int
    semantic_responses: int
    retryable_statuses: tuple[int, ...]
    transient_backoff_ms: tuple[int, ...]
    finalization_reserve_ms: int
    cell_wall_ms: int

    def __post_init__(self) -> None:
        if self.format != "epoch-transport-policy" or self.version != 3:
            raise ValueError("expected epoch-transport-policy version 3")
        for name in (
            "attempt_timeout_ms",
            "transient_attempts_per_request",
            "credential_slots",
            "transport_attempts",
            "semantic_responses",
            "finalization_reserve_ms",
            "cell_wall_ms",
        ):
            value = getattr(self, name)
            if not isinstance(value, int) or isinstance(value, bool) or value <= 0:
                raise ValueError(f"transport policy {name} must be positive")
        if self.transient_attempts_per_request > self.transport_attempts:
            raise ValueError("transport policy transient attempts exceed cell attempts")
        if self.credential_slots > self.transport_attempts:
            raise ValueError("transport policy credential slots exceed cell attempts")
        if (
            not self.retryable_statuses
            or len(set(self.retryable_statuses)) != len(self.retryable_statuses)
            or any(
                not isinstance(status, int)
                or isinstance(status, bool)
                or status < 400
                or status > 599
                for status in self.retryable_statuses
            )
        ):
            raise ValueError("transport policy retryable statuses are invalid")
        if 401 in self.retryable_statuses or 403 in self.retryable_statuses:
            raise ValueError("credential failures must not consume transient attempts")
        if (
            len(self.transient_backoff_ms)
            != self.transient_attempts_per_request - 1
            or any(
                not isinstance(delay, int)
                or isinstance(delay, bool)
                or delay <= 0
                for delay in self.transient_backoff_ms
            )
        ):
            raise ValueError("transport policy transient backoff is invalid")
        if self.cell_wall_ms != (
            self.transport_attempts * self.attempt_timeout_ms
            + self.semantic_responses * sum(self.transient_backoff_ms)
            + self.finalization_reserve_ms
        ):
            raise ValueError("transport policy wall envelope is inconsistent")

    @property
    def policy_hash(self) -> str:
        return content_id(self)

@dataclass(frozen=True)
class EndToEndTransportPolicy:
    format: str
    version: int
    attempt_timeout_ms: int
    transient_attempts_per_request: int
    credential_slots: int
    transport_attempts: int
    semantic_responses: int
    retryable_statuses: tuple[int, ...]
    transient_backoff_ms: tuple[int, ...]
    child_request_timeout_ms: int
    proxy_drain_reserve_ms: int
    finalization_reserve_ms: int
    cell_wall_ms: int

    def __post_init__(self) -> None:
        if self.format != "epoch-transport-policy" or self.version != 4:
            raise ValueError("expected epoch-transport-policy version 4")
        for name in (
            "attempt_timeout_ms",
            "transient_attempts_per_request",
            "credential_slots",
            "transport_attempts",
            "semantic_responses",
            "child_request_timeout_ms",
            "proxy_drain_reserve_ms",
            "finalization_reserve_ms",
            "cell_wall_ms",
        ):
            value = getattr(self, name)
            if not isinstance(value, int) or isinstance(value, bool) or value <= 0:
                raise ValueError(f"transport policy {name} must be positive")
        if self.transient_attempts_per_request > self.transport_attempts:
            raise ValueError("transport policy transient attempts exceed cell attempts")
        if self.credential_slots > self.transport_attempts:
            raise ValueError("transport policy credential slots exceed cell attempts")
        if (
            not self.retryable_statuses
            or len(set(self.retryable_statuses)) != len(self.retryable_statuses)
            or any(
                not isinstance(status, int)
                or isinstance(status, bool)
                or status < 400
                or status > 599
                for status in self.retryable_statuses
            )
        ):
            raise ValueError("transport policy retryable statuses are invalid")
        if 401 in self.retryable_statuses or 403 in self.retryable_statuses:
            raise ValueError("credential failures must not consume transient attempts")
        if (
            len(self.transient_backoff_ms)
            != self.transient_attempts_per_request - 1
            or any(
                not isinstance(delay, int)
                or isinstance(delay, bool)
                or delay <= 0
                for delay in self.transient_backoff_ms
            )
        ):
            raise ValueError("transport policy transient backoff is invalid")
        if self.child_request_timeout_ms < self.request_envelope_ms + 60_000:
            raise ValueError("transport policy child request timeout lacks margin")
        if self.proxy_drain_reserve_ms < self.child_request_timeout_ms:
            raise ValueError("transport policy drain reserve is shorter than child lease")
        if self.cell_wall_ms != (
            self.transport_attempts * self.attempt_timeout_ms
            + self.semantic_responses * sum(self.transient_backoff_ms)
            + self.proxy_drain_reserve_ms
            + self.finalization_reserve_ms
        ):
            raise ValueError("transport policy wall envelope is inconsistent")

    @property
    def request_envelope_ms(self) -> int:
        return (
            self.transient_attempts_per_request * self.attempt_timeout_ms
            + sum(self.transient_backoff_ms)
        )

    @property
    def policy_hash(self) -> str:
        return content_id(self)

@dataclass(frozen=True)
class TransportRequestTrace:
    ordinal: int
    attempts: int
    statuses: tuple[int, ...]
    duration_ms: int
    semantic_response: bool
    terminal_reason: str | None

    def __post_init__(self) -> None:
        if not isinstance(self.ordinal, int) or self.ordinal <= 0:
            raise ValueError("transport trace ordinal must be positive")
        if self.attempts != len(self.statuses) or self.attempts <= 0:
            raise ValueError("transport trace attempts do not match statuses")
        if not isinstance(self.duration_ms, int) or self.duration_ms < 0:
            raise ValueError("transport trace duration must be non-negative")
        if not isinstance(self.semantic_response, bool):
            raise ValueError("transport trace semantic_response must be boolean")
        if self.terminal_reason is not None and (
            not isinstance(self.terminal_reason, str)
            or not self.terminal_reason.replace("_", "").isalnum()
        ):
            raise ValueError("transport trace terminal reason is invalid")

V3_TRANSPORT_POLICY = TransportPolicy(
    "epoch-transport-policy",
    1,
    60_000,
    2,
    16,
    8,
    (408, 429, 500, 502, 503, 504),
    60_000,
    1_020_000,
)

V4_TRANSPORT_POLICY = CredentialAwareTransportPolicy(
    "epoch-transport-policy",
    2,
    60_000,
    2,
    5,
    40,
    8,
    (408, 429, 500, 502, 503, 504),
    60_000,
    2_460_000,
)

V6_TRANSPORT_POLICY = CredentialResilientTransportPolicy(
    "epoch-transport-policy",
    3,
    60_000,
    4,
    5,
    40,
    8,
    (408, 429, 500, 502, 503, 504),
    (5_000, 15_000, 30_000),
    60_000,
    2_860_000,
)

V8_TRANSPORT_POLICY = CredentialResilientTransportPolicy(
    "epoch-transport-policy",
    3,
    120_000,
    4,
    5,
    40,
    8,
    (408, 429, 500, 502, 503, 504),
    (5_000, 15_000, 30_000),
    60_000,
    5_260_000,
)

V9_TRANSPORT_POLICY = EndToEndTransportPolicy(
    "epoch-transport-policy",
    4,
    120_000,
    4,
    5,
    40,
    8,
    (408, 429, 500, 502, 503, 504),
    (5_000, 15_000, 30_000),
    600_000,
    600_000,
    60_000,
    5_860_000,
)

# Paper-development envelope: 24 successful semantic responses under one
# method-neutral one-hour cell.  Retry attempts are infrastructure accounting,
# never semantic-response credit.
EPOCH_ICLR_DEVELOPMENT_TRANSPORT_POLICY = EndToEndTransportPolicy(
    "epoch-transport-policy",
    4,
    30_000,
    3,
    1,
    72,
    24,
    (408, 429, 500, 502, 503, 504),
    (5_000, 15_000),
    180_000,
    600_000,
    360_000,
    3_600_000,
)

# One-time infrastructure repair after the v2 actual cell produced 21/21 empty
# 503 responses exactly at the 30-second deadline and zero semantic responses.
# Scientific budgets and the one-hour wall remain unchanged.
EPOCH_ICLR_DEVELOPMENT_TRANSPORT_POLICY_V2 = EndToEndTransportPolicy(
    "epoch-transport-policy",
    4,
    90_000,
    2,
    1,
    30,
    24,
    (408, 429, 500, 502, 503, 504),
    (5_000,),
    245_000,
    245_000,
    535_000,
    3_600_000,
)

# One-time method-neutral conformance budget increase after AI-Scientist v2
# exhausted the 24-response envelope without a changed candidate.  The attempt
# timeout, retry policy, child lease, drain reserve, and finalization reserve are
# unchanged; only successful-response and matching transport/wall envelopes
# scale.
EPOCH_ICLR_DEVELOPMENT_TRANSPORT_POLICY_B48 = EndToEndTransportPolicy(
    "epoch-transport-policy",
    4,
    90_000,
    2,
    1,
    60,
    48,
    (408, 429, 500, 502, 503, 504),
    (5_000,),
    245_000,
    245_000,
    535_000,
    6_420_000,
)

TransportPolicyType = (
    TransportPolicy
    | CredentialAwareTransportPolicy
    | CredentialResilientTransportPolicy
    | EndToEndTransportPolicy
)

def load_transport_policy(payload: Mapping[str, Any]) -> TransportPolicyType:
    if not isinstance(payload, Mapping):
        raise ValueError("transport policy has missing or unknown fields")
    version = payload.get("version")
    v1_expected = {
        "format",
        "version",
        "attempt_timeout_ms",
        "attempts_per_request",
        "transport_attempts",
        "semantic_responses",
        "retryable_statuses",
        "finalization_reserve_ms",
        "cell_wall_ms",
    }
    v2_expected = {
        "format",
        "version",
        "attempt_timeout_ms",
        "transient_attempts_per_request",
        "credential_slots",
        "transport_attempts",
        "semantic_responses",
        "retryable_statuses",
        "finalization_reserve_ms",
        "cell_wall_ms",
    }
    v3_expected = v2_expected | {"transient_backoff_ms"}
    v4_expected = v3_expected | {
        "child_request_timeout_ms",
        "proxy_drain_reserve_ms",
    }
    expected = (
        v1_expected
        if version == 1
        else v2_expected
        if version == 2
        else v3_expected
        if version == 3
        else v4_expected
        if version == 4
        else None
    )
    if expected is None or set(payload) != expected:
        raise ValueError("transport policy has missing or unknown fields")
    values = dict(payload)
    statuses = values["retryable_statuses"]
    if not isinstance(statuses, (list, tuple)):
        raise ValueError("transport policy retryable statuses are invalid")
    values["retryable_statuses"] = tuple(statuses)
    if version == 1:
        return TransportPolicy(**values)
    if version == 2:
        return CredentialAwareTransportPolicy(**values)
    backoff = values["transient_backoff_ms"]
    if not isinstance(backoff, (list, tuple)):
        raise ValueError("transport policy transient backoff is invalid")
    values["transient_backoff_ms"] = tuple(backoff)
    if version == 3:
        return CredentialResilientTransportPolicy(**values)
    return EndToEndTransportPolicy(**values)
