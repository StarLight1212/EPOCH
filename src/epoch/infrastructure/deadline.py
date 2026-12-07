"""One monotonic wall deadline with an explicit finalization reserve."""

from __future__ import annotations

import time
from typing import Callable

class CellDeadline:
    def __init__(
        self,
        wall_ms: int,
        finalization_reserve_ms: int,
        *,
        proxy_drain_reserve_ms: int = 0,
        clock: Callable[[], float] = time.monotonic,
    ):
        if (
            not isinstance(wall_ms, int)
            or isinstance(wall_ms, bool)
            or wall_ms <= 0
        ):
            raise ValueError("cell wall must be positive")
        if (
            not isinstance(finalization_reserve_ms, int)
            or isinstance(finalization_reserve_ms, bool)
            or finalization_reserve_ms <= 0
            or finalization_reserve_ms >= wall_ms
        ):
            raise ValueError("cell finalization reserve must lie inside wall")
        if (
            not isinstance(proxy_drain_reserve_ms, int)
            or isinstance(proxy_drain_reserve_ms, bool)
            or proxy_drain_reserve_ms < 0
            or proxy_drain_reserve_ms + finalization_reserve_ms >= wall_ms
        ):
            raise ValueError("cell drain reserve must lie inside wall")
        self._clock = clock
        self._started = clock()
        self._wall_seconds = wall_ms / 1000
        self._reserve_seconds = finalization_reserve_ms / 1000
        self._drain_reserve_seconds = proxy_drain_reserve_ms / 1000

    def _remaining(self) -> float:
        return self._wall_seconds - (self._clock() - self._started)

    def search_timeout(self) -> float:
        value = (
            self._remaining()
            - self._drain_reserve_seconds
            - self._reserve_seconds
        )
        if value <= 0:
            raise TimeoutError("cell deadline exhausted before finalization")
        return value

    def proxy_drain_timeout(self) -> float:
        value = min(
            self._drain_reserve_seconds,
            self._remaining() - self._reserve_seconds,
        )
        if value <= 0:
            raise TimeoutError("cell deadline exhausted before proxy drain")
        return value

    def finalization_timeout(self) -> float:
        value = self._remaining()
        if value <= 0:
            raise TimeoutError("cell deadline exhausted")
        return value

    def replay_timeout(
        self, instance_count: int, *, per_instance_cap: float = 5.0
    ) -> float:
        if (
            not isinstance(instance_count, int)
            or isinstance(instance_count, bool)
            or instance_count <= 0
        ):
            raise ValueError("replay instance count must be positive")
        if per_instance_cap <= 0:
            raise ValueError("replay per-instance cap must be positive")
        return min(float(per_instance_cap), self.finalization_timeout() / instance_count)
