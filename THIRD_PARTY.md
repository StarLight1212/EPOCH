# Third-party requirements and provenance

The archive does not vendor third-party repositories or datasets.

- Python 3.11 or newer.
- Runtime libraries: NumPy, SciPy, psutil, and PyYAML.
- Optional executable discovery verifiers: OR-Tools, PyZX, and SymPy
  (`pip install .[discovery-verification]`).
- Lean `leanprover/lean4:v4.19.0`.
- Mathlib `v4.19.0`.
- AlgoTune official implementation revision
  `dff9914c10800c7a031c9e8c3d4d1c8cd1b38906` and data revision
  `fc3744ffd7eebaa9e9b55427e2cda440955fdd2d`.
- AI-Scientist v1, AI-Scientist v2, OpenEvolve, and SkyDiscover/AdaEvolve
  revisions are pinned in `config/autoresearch/paper-baseline-lock-v2.json`.

Math14 uses project-frozen objectives derived from the public SkyDiscover task family.