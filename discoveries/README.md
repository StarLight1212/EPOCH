# Selected discovery demos

The package contains exactly the four algorithmic and six mathematical cases
shown in the manuscript. `claim-boundaries.json` is the authoritative map from
headline statement to included Lean entry point and remaining external bridge.

Run every scoped Lean demo:

```sh
python3 -m epoch.cli verify-lean --all
```

Run one case:

```sh
python3 -m epoch.cli verify-lean --case M1
```

Status vocabulary:

- `FULL_LEAN`: the explicit polynomial/formal statement in the package is
  fully checked; external interpretation, novelty, and priority remain
  separate.
- `CORE_LEAN_EXTERNAL_BRIDGE`: a reusable formal kernel is checked, but the
  headline statement still requires one or more external bridges.
- `EXECUTABLE_CERTIFICATE`: the full finite object is established primarily by
  an executable certificate outside the compact Lean kernel. This release
  includes the Lean kernel demo but not the large executable evidence tree.

