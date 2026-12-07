# EPOCH paper-scoped architecture

## Control flow

```text
frozen task contract
  -> public task view
  -> candidate proposal
  -> evaluator and active challenge
  -> three-valued admission
  -> append-only evidence memory
  -> frozen endpoint
  -> clean terminal replay
  -> claim and evidence seal
```

## Module map

- `core/research_policy_v2.py`: public evaluation, challenge, admission,
  memory, phase changes, verified fallback, and terminal verification.
- `core/evidence_bundle.py` and `core/research_policy_v2.py`: canonical
  evidence bundles, bounded search, active challenge, and admission.
- `control/task.py`, `control/manifest.py`, and `control/runner.py`:
  immutable task packages and the five-method schedule.
- `runtime/experiment_protocol.py` and `runtime/experiment_replay.py`:
  supervisor-owned evaluation and independent replay.
- `adapters/algotune/`: official AlgoTune correctness and timing adapter.
- `adapters/math/` and `runtime/skydiscover_evaluator.py`: Math14 task
  contracts and evaluators.
- `adapters/scientist/`: the declared AI-Scientist integration layer.
- `benchmarks/paper_benchmark.py`: exact manuscript scope constants.
- `benchmarks/manuscript-summary.json`: rounded Tables 1-3 only.
- `verification/discoveries/` and `discoveries/lean/`: executable and Lean
  artifacts for the four algorithmic and six mathematical headline cases.

## Evidence boundaries

The code separates four evidence levels:

1. deterministic implementation tests;
2. rounded manuscript-summary integrity;
3. exact or exhaustive executable certificates;
4. Lean-checked statements with explicit external bridges.
