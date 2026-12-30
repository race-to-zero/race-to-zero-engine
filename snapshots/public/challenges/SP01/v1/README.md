# SP01 (v1) — Sparse Cholesky fill-in ordering (chordal completion)

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `mathematical_subproblem`
- **Lifecycle / Headroom status:** `open` / `HEADROOM_UNKNOWN`
- **Executable scope:** Exact symmetric sparse Cholesky chordal fill-in ordering on 3x3, 3x4, and 4x4 2D grids. Minimizes exact fill-in edge count (with Cholesky FLOPs sum d_v*(d_v+1) checked in Lean).
- **Headroom note:** Open for algorithmic discovery; neither a tight Lean lower bound nor a strictly better valid candidate has been established yet.
- **Verifier theorem:** `RaceToZero.Families.GraphElimination.checkFillInElim_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Symbolic fill-in edge count on unweighted grid graphs; excludes numerical pivoting and hardware latency.

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Chordal fill-in edges`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `SP01-1` | `num_edges=12` | `8` | `5` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `SP01-2` | `num_edges=17` | `18` | `9` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `SP01-3` | `num_edges=24` | `27` | `18` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| **Total** | | **`53`** | **`32`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** | **`yes`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/SP01/v1/reference.sbean
python3 -m checkers.replay --input challenges/SP01/v1/reference.sbean
```
