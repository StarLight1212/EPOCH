"""Baseline-native control files for the common experiment artifact."""

from __future__ import annotations

from hashlib import sha256
from pathlib import Path

from epoch.runtime.native import NativeWorkspace
from epoch.control.task import ResearchTaskPackage, seal_research_task
from epoch.core.canonical import canonical_json, content_id

_SUPPORTED = {
    "epoch",
    "openevolve",
    "adaevolve",
    "ai-scientist-v1",
    "ai-scientist-v2",
}
_CANONICAL = (
    "README.md",
    "experiment.py",
    "epoch_task_api.py",
    "public_data.json",
    "task.json",
)

_OPENEVOLVE_EVALUATOR = r'''"""Evaluate one evolved common experiment through the parent supervisor."""
from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

_WORKSPACE = Path(__file__).resolve().parents[1]
_REPLAY_PYTHON = Path(__EVALUATOR_PYTHON__)

def _observation(stdout):
    for line in reversed(stdout.splitlines()):
        try:
            value = json.loads(line)
        except json.JSONDecodeError:
            continue
        if isinstance(value, dict) and set(value) == {"correct", "score"}:
            return value
    return {"correct": False, "score": 0.0}

def evaluate(program_path):
    source = Path(program_path).resolve()
    evaluations = _WORKSPACE / "native" / "common-evaluations"
    evaluations.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="candidate-", dir=evaluations) as directory:
        root = Path(directory)
        shutil.copyfile(source, root / "experiment.py")
        shutil.copyfile(_WORKSPACE / "epoch_task_api.py", root / "epoch_task_api.py")
        environment = dict(os.environ)
        inherited = environment.get("PYTHONPATH", "")
        environment["PYTHONPATH"] = str(_WORKSPACE) + (
            os.pathsep + inherited if inherited else ""
        )
        completed = subprocess.run(
            (str(_REPLAY_PYTHON), "experiment.py"),
            cwd=root,
            env=environment,
            capture_output=True,
            text=True,
            timeout=__EVALUATOR_TIMEOUT_SECONDS__,
            check=False,
        )
    result = _observation(completed.stdout) if completed.returncode == 0 else {"correct": False, "score": 0.0}
    correct = result.get("correct") is True
    score = float(result.get("score", 0.0)) if correct else 0.0
    return {
        "combined_score": score,
        "correctness": 1.0 if correct else 0.0,
        "objective": score,
    }
'''

def _bound_evaluator_source(task: ResearchTaskPackage, timeout: int) -> str:
    replay_python = task.metadata.get("replay_python", task.public_evaluator[0])
    if not isinstance(replay_python, str) or not replay_python:
        raise ValueError("native evaluator requires the frozen replay Python")
    return (
        _OPENEVOLVE_EVALUATOR.replace(
            "__EVALUATOR_TIMEOUT_SECONDS__", str(timeout)
        ).replace("__EVALUATOR_PYTHON__", repr(replay_python))
    )

def _write(root: Path, relative: str, text: str, generated: dict[str, str]) -> None:
    path = root / relative
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")
    generated[relative] = sha256(text.encode("utf-8")).hexdigest()

def _openevolve(
    task: ResearchTaskPackage,
    root: Path,
    seed: int,
    generated: dict[str, str],
    *,
    model: str,
    proxy_request_timeout_seconds: int | None = None,
) -> None:
    model_timeout = (
        120
        if proxy_request_timeout_seconds is None
        else proxy_request_timeout_seconds
    )
    evaluator_timeout = int(task.metadata.get("replay_timeout_seconds", 120))
    if not 1 <= evaluator_timeout <= 3_600:
        raise ValueError("OpenEvolve evaluator timeout must lie in [1, 3600]")
    config = f'''max_iterations: {task.limits.semantic_calls}
checkpoint_interval: {max(1, task.limits.semantic_calls)}
random_seed: {seed}
diff_based_evolution: true
max_code_length: 40000
llm:
  models:
    - name: "{model}"
      weight: 1.0
  evaluator_models:
    - name: "{model}"
      weight: 1.0
  api_base: "${{OPENAI_BASE_URL}}"
  api_key: "${{OPENAI_API_KEY}}"
  temperature: 0.7
  max_tokens: 4096
  timeout: {model_timeout}
  retries: 0
  reasoning_effort: "none"
prompt:
  system_message: "Improve the complete experiment for the stated public objective. Preserve solve(instance), run_public, and deterministic correctness."
  evaluator_system_message: "Analyze only the shared public-experiment observation. Never infer or request hidden cases."
  num_top_programs: 2
  num_diverse_programs: 1
  include_artifacts: true
database:
  in_memory: true
  log_prompts: false
  population_size: 64
  archive_size: 16
  num_islands: 2
  feature_dimensions: ["complexity", "diversity"]
  feature_bins: 8
evaluator:
  timeout: {evaluator_timeout}
  max_retries: 0
  cascade_evaluation: false
  parallel_evaluations: 1
  use_llm_feedback: false
evolution_trace:
  enabled: true
  format: "jsonl"
  include_code: false
  include_prompts: false
'''
    _write(root, "native/openevolve.yaml", config, generated)
    evaluator_source = _bound_evaluator_source(task, evaluator_timeout)
    _write(
        root,
        "native/openevolve_evaluator.py",
        evaluator_source,
        generated,
    )

def _adaevolve(
    task: ResearchTaskPackage,
    root: Path,
    seed: int,
    generated: dict[str, str],
    *,
    model: str,
    proxy_request_timeout_seconds: int | None = None,
) -> None:
    model_timeout = (
        120
        if proxy_request_timeout_seconds is None
        else proxy_request_timeout_seconds
    )
    evaluator_timeout = int(task.metadata.get("replay_timeout_seconds", 120))
    if not 1 <= evaluator_timeout <= 3_600:
        raise ValueError("AdaEvolve evaluator timeout must lie in [1, 3600]")
    config = f'''max_iterations: {task.limits.semantic_calls}
checkpoint_interval: {max(1, task.limits.semantic_calls)}
log_level: "INFO"
diff_based_generation: true
max_solution_length: 40000
max_parallel_iterations: 1
llm:
  models:
    - name: "{model}"
      weight: 1.0
  api_base: "${{OPENAI_BASE_URL}}"
  api_key: "${{OPENAI_API_KEY}}"
  temperature: 0.7
  max_tokens: 4096
  timeout: {model_timeout}
  retries: 0
  retry_delay: 0
  reasoning_effort: "none"
prompt:
  template: "default"
  system_message: "Improve the complete experiment for the stated public objective. Preserve solve(instance), run_public, deterministic correctness, and the editable-file contract."
  evaluator_system_message: "Use only the shared public-experiment observation. Never infer or request hidden cases."
search:
  type: "adaevolve"
  num_context_programs: 3
  database:
    db_path: "native/adaevolve-output/database"
    log_prompts: false
    population_size: 20
    num_islands: 2
    random_seed: {seed}
    archive_size: 32
    migration_interval: 8
    migration_count: 2
    max_islands: 2
    use_dynamic_islands: true
    use_paradigm_breakthrough: true
evaluator:
  timeout: {evaluator_timeout}
  max_retries: 0
  cascade_evaluation: false
  inject_evaluator_context: false
  llm_as_judge: false
monitor:
  enabled: false
'''
    _write(root, "native/adaevolve.yaml", config, generated)
    evaluator_source = _bound_evaluator_source(task, evaluator_timeout)
    _write(root, "native/adaevolve_evaluator.py", evaluator_source, generated)

def _v1(task: ResearchTaskPackage, root: Path, generated: dict[str, str]) -> None:
    candidate = (root / "experiment.py").read_text(encoding="utf-8")
    _write(root, "native/v1-initial.py", candidate, generated)
    _write(
        root,
        "plot.py",
        "# Common executable benchmark: the public metric needs no plot.\n",
        generated,
    )
    _write(root, "notes.txt", f"# Public research question\n{task.question}\n", generated)
    initial = float(task.metadata["starting_public_score"])
    _write(
        root,
        "run_0/final_info.json",
        canonical_json(
            {"correct": {"means": 1.0}, "score": {"means": initial}}
        )
        + "\n",
        generated,
    )

def _v2(
    task: ResearchTaskPackage,
    root: Path,
    seed: int,
    generated: dict[str, str],
    *,
    model: str,
) -> None:
    minimum_candidates = int(task.metadata.get("native_canary_min_candidates", 1))
    if minimum_candidates not in {1, 2}:
        raise ValueError("AI-Scientist v2 canary candidate count must be one or two")
    for relative in _CANONICAL:
        text = (root / relative).read_text(encoding="utf-8")
        _write(root, f"native/v2-data/{relative}", text, generated)
    code = (root / "experiment.py").read_text(encoding="utf-8")
    proposal = {
        "Title": "Common executable research experiment",
        "Abstract": task.question,
        "Short Hypothesis": (
            "A program-level research change can improve the shared public objective "
            "while preserving the declared callable and executable experiment contract."
        ),
        "Experiments": [
            "Execute the supplied experiment.py, retain solve(instance) and run_public, "
            "and compare deterministic public_score observations under the fixed budget."
        ],
        "Risk Factors and Limitations": [
            "A public improvement can overfit visible instances or break clean replay."
        ],
        "Code": code,
    }
    _write(root, "native/v2-task.json", canonical_json(proposal) + "\n", generated)
    config = f'''data_dir: native/v2-data
desc_file: native/v2-task.json
preprocess_data: false
goal: null
eval: null
log_dir: native/v2-logs
workspace_dir: native/v2-workspaces
copy_data: true
exp_name: common-{task.task_id}-{seed}
exec:
  timeout: 30
  agent_file_name: experiment.py
  format_tb_ipython: false
generate_report: false
report:
  model: {model}
  temp: 0.0
  max_tokens: 4096
  thinking: {{type: disabled, budget_tokens: null}}
  betas: "0.1,0.1"
experiment:
  num_syn_datasets: 1
debug:
  stage4: false
agent:
  type: sequential
  num_workers: 1
  stages:
    stage1_max_iters: {minimum_candidates}
    stage2_max_iters: 0
    stage3_max_iters: 0
    stage4_max_iters: 0
  steps: {minimum_candidates}
  k_fold_validation: 1
  multi_seed_eval: {{num_seeds: 1}}
  expose_prediction: false
  data_preview: false
  code:
    model: {model}
    temp: 0.7
    max_tokens: 4096
    thinking: {{type: disabled, budget_tokens: null}}
    betas: "0.1,0.1"
  feedback:
    model: {model}
    temp: 0.0
    max_tokens: 4096
    thinking: {{type: disabled, budget_tokens: null}}
    betas: "0.1,0.1"
  vlm_feedback:
    model: {model}
    temp: 0.0
    max_tokens: 4096
    thinking: {{type: disabled, budget_tokens: null}}
    betas: "0.1,0.1"
  search:
    max_debug_depth: 0
    debug_prob: 0.0
    num_drafts: 1
'''
    _write(root, "native/ai-scientist-v2.yaml", config, generated)

def prepare_common_experiment_workspace(
    method: str,
    task: ResearchTaskPackage,
    root: Path,
    *,
    seed: int,
    proxy_request_timeout_seconds: int | None = None,
) -> NativeWorkspace:
    """Add only native control files; never rewrite canonical task files."""
    if method not in _SUPPORTED:
        raise ValueError(f"unsupported common experiment method: {method}")
    if task.artifact_contract.candidate_path != "experiment.py":
        raise ValueError("common experiment candidate must be experiment.py")
    if not isinstance(seed, int) or isinstance(seed, bool) or seed < 0:
        raise ValueError("seed must be a non-negative integer")
    if proxy_request_timeout_seconds is not None and (
        not isinstance(proxy_request_timeout_seconds, int)
        or isinstance(proxy_request_timeout_seconds, bool)
        or proxy_request_timeout_seconds <= 0
    ):
        raise ValueError("proxy request timeout must be a positive integer")
    root = Path(root)
    for relative in _CANONICAL:
        path = root / relative
        if not path.is_file() or path.is_symlink():
            raise ValueError(f"missing canonical common experiment file: {relative}")
    native = root / "native"
    if native.exists():
        raise ValueError("native directory must be absent before generation")
    generated: dict[str, str] = {}
    model = task.metadata.get("model", "DeepSeek-V4-Flash")
    if not isinstance(model, str) or not model.strip() or "\n" in model:
        raise ValueError("task model binding must be one non-empty line")
    if method == "openevolve":
        _openevolve(
            task,
            root,
            seed,
            generated,
            model=model,
            proxy_request_timeout_seconds=proxy_request_timeout_seconds,
        )
    elif method == "adaevolve":
        _adaevolve(
            task,
            root,
            seed,
            generated,
            model=model,
            proxy_request_timeout_seconds=proxy_request_timeout_seconds,
        )
    elif method == "ai-scientist-v1":
        _v1(task, root, generated)
    elif method == "ai-scientist-v2":
        _v2(task, root, seed, generated, model=model)
    return NativeWorkspace(
        method,
        seal_research_task(task),
        content_id(dict(sorted(generated.items()))),
        generated,
    )
