"""Standard-library public API copied byte-for-byte into experiment tasks."""

from __future__ import annotations

import inspect
import json
import math
import os
from pathlib import Path
import sys
from urllib.request import ProxyHandler, Request, build_opener

def _public_eval_timeout():
    value = float(os.environ.get("EPOCH_PUBLIC_EVAL_TIMEOUT_SECONDS", "120"))
    if not math.isfinite(value) or value <= 0:
        raise RuntimeError("public evaluator timeout must be positive")
    return value

def _canonical_observation(value):
    if not isinstance(value, dict) or set(value) != {"correct", "score"}:
        raise RuntimeError("public evaluator returned an invalid observation")
    correct = value["correct"]
    score = value["score"]
    if type(correct) is not bool:
        raise RuntimeError("public evaluator returned invalid correctness")
    if isinstance(score, bool) or not isinstance(score, (int, float)):
        raise RuntimeError("public evaluator returned an invalid score")
    score = float(score)
    if not math.isfinite(score) or not 0.0 <= score <= 1.0:
        raise RuntimeError("public evaluator score is outside [0,1]")
    return {"correct": correct, "score": score}

def _argument_out_dir():
    for index, value in enumerate(sys.argv[1:]):
        if value.startswith("--out_dir="):
            return value.split("=", 1)[1]
        if value == "--out_dir" and index + 2 <= len(sys.argv) - 1:
            return sys.argv[index + 2]
    return None

def _write_native_views(observation, *, out_dir=None):
    selected = out_dir if out_dir is not None else _argument_out_dir()
    if selected is not None:
        output = Path(selected)
        output.mkdir(parents=True, exist_ok=True)
        payload = {
            "correct": {"means": 1.0 if observation["correct"] else 0.0},
            "score": {"means": observation["score"]},
        }
        (output / "final_info.json").write_text(
            json.dumps(payload, sort_keys=True, separators=(",", ":")) + "\n",
            encoding="utf-8",
        )
    try:
        import numpy
    except ImportError:
        return
    working = Path.cwd() / "working"
    working.mkdir(exist_ok=True)
    numpy.save(
        working / "experiment_data.npy",
        {
            "epoch_public": {
                "metrics": {"public_score": [observation["score"]]},
                "correct": [observation["correct"]],
            }
        },
    )

def run_public(solve, *, out_dir=None):
    """Ask the parent supervisor to replay this candidate on public cases."""
    if os.environ.get("EPOCH_REPLAY_IMPORT") == "1":
        return {"correct": False, "score": 0.0, "import_only": True}
    candidate = Path(inspect.getsourcefile(solve) or "").resolve()
    payload = json.dumps(
        {"candidate": str(candidate)}, sort_keys=True, separators=(",", ":")
    ).encode("utf-8")
    request = Request(
        os.environ["EPOCH_PUBLIC_EVAL_URL"],
        data=payload,
        headers={
            "Authorization": "Bearer " + os.environ["EPOCH_PUBLIC_EVAL_TOKEN"],
            "Content-Type": "application/json",
        },
        method="POST",
    )
    opener = build_opener(ProxyHandler({}))
    with opener.open(request, timeout=_public_eval_timeout()) as response:
        observation = _canonical_observation(json.loads(response.read()))
    print(json.dumps(observation, sort_keys=True, separators=(",", ":")))
    _write_native_views(observation, out_dir=out_dir)
    return observation
