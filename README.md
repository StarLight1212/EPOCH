# EPOCH paper-scoped supplementary code

This archive contains the implementation and verification artifacts that map
to the experiments and discovery cases reported in the EPOCH manuscript.  

Included empirical scopes:

- AlgoTune: twelve frozen official tasks, five methods, three registered seeds,
  a 48-semantic-call search budget, the first eight official training rows as
  the public view, and the first 32 official test rows as terminal replay.
- Math14: fourteen project-frozen objectives, five methods, and three seeds.
- Discovery: the four algorithmic and six mathematical headline cases listed
  in `discoveries/claim-boundaries.json`.

## Quick checks

Install the package, then run:

```sh
python3 -m epoch.cli verify-package
python3 -m epoch.cli verify-project
python3 -m epoch.cli verify-benchmarks
```

The project verifier uses the standard-library `unittest` runner; `pytest`
is not required.

For the ten scoped Lean cases, install Lean 4.19.0 and Mathlib v4.19.0:

```sh
lake update
lake exe cache get
python3 -m epoch.cli verify-lean --all
```

The Lean command compiles dependency closures, rejects `sorry`, `admit`,
and user axioms, checks expected theorem names, and requires case-specific
source mutations to fail.