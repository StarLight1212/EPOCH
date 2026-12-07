"""Process helpers shared by the paper experiment executor."""

from __future__ import annotations

import os
from pathlib import Path

from epoch.infrastructure.proxy import LocalOpenAIProxy


def resolve_execution_command(
    command: tuple[str, ...], repo_root: Path
) -> tuple[str, ...]:
    """Resolve only repository-owned executables and upstream roots."""
    repo_root = Path(repo_root).resolve()
    result: list[str] = []
    for index, item in enumerate(command):
        should_resolve = index in {0, 1} or (
            index > 0 and command[index - 1] == "--upstream"
        )
        candidate = repo_root / item
        if should_resolve and not Path(item).is_absolute() and candidate.exists():
            result.append(str(candidate.absolute()))
        else:
            result.append(item)
    return tuple(result)


def _child_environment(
    proxy: LocalOpenAIProxy,
    repo_root: Path,
    *,
    model: str = "DeepSeek-V4-Flash",
    proxy_request_timeout_seconds: int | None = None,
) -> dict[str, str]:
    """Build the bounded child environment used by the registered schedule."""
    if not isinstance(model, str) or not model.strip() or "\n" in model:
        raise ValueError("child model must be one non-empty line")
    if proxy_request_timeout_seconds is not None and (
        not isinstance(proxy_request_timeout_seconds, int)
        or isinstance(proxy_request_timeout_seconds, bool)
        or proxy_request_timeout_seconds <= 0
    ):
        raise ValueError("proxy request timeout must be a positive integer")
    environment: dict[str, str] = {}
    for name in (
        "PATH",
        "HOME",
        "TMPDIR",
        "LANG",
        "LC_ALL",
        "SSL_CERT_FILE",
        "SSL_CERT_DIR",
        "REQUESTS_CA_BUNDLE",
    ):
        value = os.environ.get(name)
        if value:
            environment[name] = value
    baseline_bin = str(
        Path(repo_root).resolve() / ".tools" / "baselines" / ".venv" / "bin"
    )
    environment["PATH"] = baseline_bin + os.pathsep + environment.get("PATH", "")
    environment.update(proxy.child_environment())
    environment.update(
        {
            "EPOCH_MODEL": model,
            "PYTHONHASHSEED": "0",
            "PYTHONPATH": str(repo_root / "src"),
            "CUDA_VISIBLE_DEVICES": "",
            "TOKENIZERS_PARALLELISM": "false",
        }
    )
    if proxy_request_timeout_seconds is not None:
        environment["EPOCH_PROXY_REQUEST_TIMEOUT_SECONDS"] = str(
            proxy_request_timeout_seconds
        )
    return environment
