"""Track, terminate, and verify cleanup of descendants owned by a native wrapper."""
from __future__ import annotations

import os
import threading
import time

import psutil

class OwnedDescendantTracker:
    def __init__(self, *, root_pid: int | None = None, interval: float = 0.05):
        if interval <= 0 or interval > 0.5:
            raise ValueError("invalid descendant sampling interval")
        self.root_pid = os.getpid() if root_pid is None else int(root_pid)
        self.interval = float(interval)
        self._known: dict[tuple[int, float], psutil.Process] = {}
        self._stop = threading.Event()
        self._thread: threading.Thread | None = None

    def _sample(self) -> None:
        try:
            root = psutil.Process(self.root_pid)
            for child in root.children(recursive=True):
                try:
                    self._known[(child.pid, child.create_time())] = child
                except (psutil.NoSuchProcess, psutil.ZombieProcess):
                    pass
        except (psutil.NoSuchProcess, psutil.ZombieProcess):
            pass

    def _run(self) -> None:
        while not self._stop.wait(self.interval):
            self._sample()

    def start(self) -> "OwnedDescendantTracker":
        if self._thread is not None:
            raise RuntimeError("descendant tracker already started")
        self._sample()
        self._thread = threading.Thread(target=self._run, daemon=True)
        self._thread.start()
        return self

    def _living(self) -> list[psutil.Process]:
        living = []
        for identity, process in self._known.items():
            try:
                if (
                    process.create_time() == identity[1]
                    and process.is_running()
                    and process.status() != psutil.STATUS_ZOMBIE
                ):
                    living.append(process)
            except (psutil.NoSuchProcess, psutil.ZombieProcess):
                pass
        return living

    def close(self, *, grace_seconds: float = 10.0) -> dict:
        if self._thread is None:
            raise RuntimeError("descendant tracker was not started")
        if grace_seconds < 0 or grace_seconds > 30:
            raise ValueError("invalid descendant cleanup grace")
        self._sample()
        self._stop.set()
        self._thread.join(timeout=1.0)
        initially_living = self._living()
        for process in initially_living:
            try:
                process.terminate()
            except (psutil.NoSuchProcess, psutil.ZombieProcess):
                pass
        _, alive = psutil.wait_procs(initially_living, timeout=grace_seconds)
        killed = []
        for process in alive:
            try:
                process.kill()
                killed.append(process.pid)
            except (psutil.NoSuchProcess, psutil.ZombieProcess):
                pass
        psutil.wait_procs(alive, timeout=min(2.0, grace_seconds))
        survivors = [process.pid for process in self._living()]
        return {
            "format": "epoch-owned-descendant-cleanup",
            "version": 1,
            "root_pid": self.root_pid,
            "sample_interval_seconds": self.interval,
            "observed_identities": [
                {"pid": pid, "create_time": created}
                for pid, created in sorted(self._known)
            ],
            "living_at_cleanup": [process.pid for process in initially_living],
            "forced_kill_pids": sorted(killed),
            "surviving_pids": sorted(survivors),
            "clean": not survivors,
        }
