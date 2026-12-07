# Manuscript benchmark summary audit

`manuscript-summary.json` records the rounded values printed in manuscript
Tables 1-3 together with the frozen protocol metadata:

- AlgoTune: 12 tasks, 5 methods, 3 seeds, 48 semantic calls, 8 public training
  rows, and 32 terminal test rows;
- Math14: 14 objectives, 5 methods, and 3 seeds;
- AgentHPO: 6 tasks and the full/no-memory/no-falsifier/no-proof/no-phase
  variants.

Run:

```sh
python3 -m epoch.cli verify-benchmarks
```

This validates table values, ranks, ordering, score bounds, and protocol scope.