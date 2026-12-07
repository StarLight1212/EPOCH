"""Exact, replayable resource accounting shared by AutoResearch methods."""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass, fields
import re
from types import MappingProxyType
from typing import Any, Iterable, Mapping

from epoch.core.canonical import canonical_json, content_id

_EVENT_TO_RESOURCE = {
    "transport_attempt": "transport_attempts",
    "semantic_call": "semantic_calls",
    "prompt_tokens": "prompt_tokens",
    "completion_tokens": "completion_tokens",
    "candidate": "candidates",
    "public_execution": "public_executions",
    "verifier_execution": "verifier_executions",
    "cpu_ms": "cpu_ms",
    "accelerator_ms": "accelerator_ms",
    "peak_memory_mb": "peak_memory_mb",
    "wall_ms": "wall_ms",
}
_PEAK_RESOURCES = {"peak_memory_mb", "wall_ms"}
_STATUS = re.compile(r"^[a-z0-9][a-z0-9._-]*$")

class BudgetExceeded(RuntimeError):
    """Raised before an event that would cross a frozen resource cap."""

@dataclass(frozen=True)
class ResearchBudget:
    transport_attempts: int
    semantic_calls: int
    prompt_tokens: int
    completion_tokens: int
    candidates: int
    public_executions: int
    verifier_executions: int
    cpu_ms: int
    accelerator_ms: int
    peak_memory_mb: int
    wall_ms: int

    def __post_init__(self) -> None:
        for field in fields(self):
            value = getattr(self, field.name)
            minimum = 0 if field.name == "accelerator_ms" else 1
            if not isinstance(value, int) or isinstance(value, bool) or value < minimum:
                relation = "non-negative" if minimum == 0 else "positive"
                raise ValueError(f"{field.name} must be a {relation} integer")

@dataclass(frozen=True)
class BudgetEvent:
    kind: str
    amount: int = 1
    status: str = "ok"
    metadata: Mapping[str, Any] | None = None

    def __post_init__(self) -> None:
        if self.kind not in _EVENT_TO_RESOURCE:
            raise ValueError(f"unknown budget event: {self.kind}")
        if not isinstance(self.amount, int) or isinstance(self.amount, bool) or self.amount <= 0:
            raise ValueError("budget event amount must be a positive integer")
        if not isinstance(self.status, str) or _STATUS.fullmatch(self.status) is None:
            raise ValueError("budget event status must be a stable identifier")
        metadata = {} if self.metadata is None else dict(self.metadata)
        if any(not isinstance(key, str) or not key for key in metadata):
            raise ValueError("budget event metadata keys must be non-empty strings")
        canonical_json(metadata)
        object.__setattr__(self, "metadata", MappingProxyType(metadata))

class ResearchBudgetLedger:
    def __init__(self, budget: ResearchBudget):
        self.budget = budget
        self._events: list[BudgetEvent] = []
        self._usage = {field.name: 0 for field in fields(budget)}
        self._statuses: Counter[str] = Counter()

    @property
    def events(self) -> tuple[BudgetEvent, ...]:
        return tuple(self._events)

    def append(self, event: BudgetEvent) -> None:
        resource = _EVENT_TO_RESOURCE[event.kind]
        current = self._usage[resource]
        proposed = (
            max(current, event.amount)
            if resource in _PEAK_RESOURCES
            else current + event.amount
        )
        cap = getattr(self.budget, resource)
        if proposed > cap:
            raise BudgetExceeded(
                f"{resource} budget exceeded: proposed={proposed}, cap={cap}"
            )
        self._usage[resource] = proposed
        self._events.append(event)
        self._statuses[event.status] += 1

    def snapshot(self) -> dict[str, Any]:
        return {
            "format": "epoch-research-budget-ledger",
            "version": 1,
            "budget": {field.name: getattr(self.budget, field.name) for field in fields(self.budget)},
            "usage": dict(self._usage),
            "statuses": dict(sorted(self._statuses.items())),
            "event_count": len(self._events),
            "events_hash": content_id(self.events),
        }

    @property
    def snapshot_hash(self) -> str:
        return content_id(self.snapshot())

    @classmethod
    def replay(
        cls, budget: ResearchBudget, events: Iterable[BudgetEvent]
    ) -> "ResearchBudgetLedger":
        ledger = cls(budget)
        for event in events:
            ledger.append(event)
        return ledger
