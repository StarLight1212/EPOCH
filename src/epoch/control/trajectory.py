"""Method-neutral validation for parent-owned public search trajectories."""

from __future__ import annotations

import math
from typing import Any, Iterable

RESOURCE_FIELDS = (
    "semantic_calls",
    "transport_attempts",
    "prompt_tokens",
    "completion_tokens",
    "elapsed_ms",
)
REQUIRED_FIELDS = (
    "ordinal",
    "phase",
    "candidate_sha256",
    "observation_sha256",
    "correct",
    "score",
    *RESOURCE_FIELDS,
    "usage_complete",
)

def _sha256(value: Any) -> bool:
    return (
        isinstance(value, str)
        and len(value) == 64
        and all(character in "0123456789abcdef" for character in value)
    )

def validate_public_trajectory(
    events: Iterable[dict[str, Any]], *, final_candidate_sha256: str
) -> dict[str, Any]:
    rows = tuple(events)
    if not rows:
        raise ValueError("trajectory must contain at least one public evaluation")
    if not _sha256(final_candidate_sha256):
        raise ValueError("final candidate hash is invalid")
    previous = {field: 0 for field in RESOURCE_FIELDS}
    bound = False
    for expected_ordinal, event in enumerate(rows, 1):
        if not isinstance(event, dict) or any(field not in event for field in REQUIRED_FIELDS):
            raise ValueError("trajectory event is missing a required field")
        if event["ordinal"] != expected_ordinal:
            raise ValueError("trajectory ordinals must be contiguous")
        if event["phase"] not in {"initial", "search"}:
            raise ValueError("trajectory phase is invalid")
        if not _sha256(event["candidate_sha256"]) or not _sha256(
            event["observation_sha256"]
        ):
            raise ValueError("trajectory hash is invalid")
        if type(event["correct"]) is not bool:
            raise ValueError("trajectory correctness must be boolean")
        score = event["score"]
        if (
            isinstance(score, bool)
            or not isinstance(score, (int, float))
            or not math.isfinite(score)
            or not 0.0 <= score <= 1.0
        ):
            raise ValueError("trajectory score is invalid")
        for field in RESOURCE_FIELDS:
            value = event[field]
            if not isinstance(value, int) or isinstance(value, bool) or value < previous[field]:
                raise ValueError(f"trajectory {field} is invalid or decreased")
            previous[field] = value
        if event["usage_complete"] is not True:
            raise ValueError("trajectory token usage is incomplete")
        bound = bound or (
            event["phase"] == "search"
            and event["candidate_sha256"] == final_candidate_sha256
        )
    if not bound:
        raise ValueError("final candidate lacks an authoritative search event")
    return {
        "event_count": len(rows),
        "final_candidate_sha256": final_candidate_sha256,
        "final_resources": previous,
        "usage_complete": True,
        "bound_search_event": True,
    }
