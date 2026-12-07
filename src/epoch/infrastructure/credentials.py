"""Concurrent credential health and lease management without secret evidence."""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from hashlib import sha256
from threading import RLock, Semaphore
import time
from typing import Callable

from epoch.infrastructure.upstream import ProxyTransportResponse
from epoch.core.canonical import canonical_json

Transport = Callable[[dict, str], ProxyTransportResponse]

@dataclass(frozen=True)
class CredentialHealth:
    slot: int
    status: int | str
    duration_ms: int
    eligible: bool
    payload_hash: str

def probe_credentials(
    keys: tuple[str, ...],
    transport: Transport,
    payload: dict,
    *,
    clock: Callable[[], float] = time.monotonic,
) -> tuple[CredentialHealth, ...]:
    """Probe all configured slots concurrently and return secret-free evidence."""
    clean = tuple(key.strip() for key in keys)
    if not clean or any(not key for key in clean) or len(set(clean)) != len(clean):
        raise ValueError("credential probe requires unique non-empty slots")
    if not isinstance(payload, dict):
        raise ValueError("credential probe payload must be an object")
    payload_hash = sha256(canonical_json(payload).encode("utf-8")).hexdigest()

    def probe(item: tuple[int, str]) -> CredentialHealth:
        index, key = item
        started = clock()
        try:
            response = transport(payload, key)
            if not isinstance(response, ProxyTransportResponse):
                status: int | str = "InvalidTransportResponse"
            else:
                status = response.status
        except Exception as error:  # Health evidence records only the class.
            status = type(error).__name__
        duration_ms = max(0, int((clock() - started) * 1000))
        return CredentialHealth(
            slot=index + 1,
            status=status,
            duration_ms=duration_ms,
            eligible=status == 200,
            payload_hash=payload_hash,
        )

    with ThreadPoolExecutor(max_workers=len(clean)) as executor:
        health = tuple(executor.map(probe, enumerate(clean)))
    return tuple(sorted(health, key=lambda item: item.slot))

class CredentialLeasePool:
    """Keep one in-flight request per eligible configured credential slot."""

    def __init__(self, keys: tuple[str, ...], eligible_slots: tuple[int, ...]):
        clean = tuple(key.strip() for key in keys)
        if not clean or any(not key for key in clean) or len(set(clean)) != len(clean):
            raise ValueError("credential pool requires unique non-empty slots")
        if (
            not eligible_slots
            or len(set(eligible_slots)) != len(eligible_slots)
            or any(
                not isinstance(slot, int)
                or isinstance(slot, bool)
                or slot <= 0
                or slot > len(clean)
                for slot in eligible_slots
            )
        ):
            raise ValueError("eligible credential slots are invalid")
        self.__keys = clean
        self._configured_slots = len(clean)
        self._eligible = set(eligible_slots)
        self._order = tuple(eligible_slots)
        self._semaphores = {
            slot: Semaphore(1) for slot in range(1, self._configured_slots + 1)
        }
        self._lock = RLock()

    @property
    def eligible_slots(self) -> tuple[int, ...]:
        with self._lock:
            return tuple(slot for slot in self._order if slot in self._eligible)

    def public_state(self) -> dict:
        slots = self.eligible_slots
        return {
            "format": "epoch-credential-lease-pool",
            "version": 1,
            "configured_slots": self._configured_slots,
            "eligible_slots": slots,
            "worker_count": len(slots),
        }

    def quarantine(self, slot: int) -> None:
        if (
            not isinstance(slot, int)
            or isinstance(slot, bool)
            or slot <= 0
            or slot > self._configured_slots
        ):
            raise ValueError("credential slot is invalid")
        with self._lock:
            self._eligible.discard(slot)

    def ordered_credentials(
        self, schedule_ordinal: int
    ) -> tuple[tuple[str, ...], tuple[int, ...]]:
        if (
            not isinstance(schedule_ordinal, int)
            or isinstance(schedule_ordinal, bool)
            or schedule_ordinal <= 0
        ):
            raise ValueError("schedule ordinal must be positive")
        slots = self.eligible_slots
        if not slots:
            return (), ()
        offset = (schedule_ordinal - 1) % len(slots)
        rotated = slots[offset:] + slots[:offset]
        keys = tuple(self.__keys[slot - 1] for slot in rotated)
        return keys, rotated

    def call(
        self,
        slot: int,
        payload: dict,
        upstream: Transport,
    ) -> ProxyTransportResponse:
        if (
            not isinstance(slot, int)
            or isinstance(slot, bool)
            or slot <= 0
            or slot > self._configured_slots
        ):
            raise ValueError("credential slot is invalid")
        with self._lock:
            if slot not in self._eligible:
                return ProxyTransportResponse(401, b"")
        semaphore = self._semaphores[slot]
        with semaphore:
            with self._lock:
                if slot not in self._eligible:
                    return ProxyTransportResponse(401, b"")
            response = upstream(payload, self.__keys[slot - 1])
            if not isinstance(response, ProxyTransportResponse):
                return ProxyTransportResponse(503, b"")
            if response.status in {401, 403}:
                self.quarantine(slot)
            body = response.body if response.status == 200 else b""
            return ProxyTransportResponse(response.status, body)
