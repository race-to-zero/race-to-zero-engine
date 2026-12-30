# ML117 (v1) -- Winograd F(4,3), F(2x2,3x3), and F(6,3) minimal-addition transform circuits

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `mathematical_subproblem`
- **Status:** `review` / `draft` (staged for maintainer review; NOT yet in `open_races.json`)
- **Executable scope:** Exact straight-line integer add/sub DAG synthesis for canonical Winograd/Cook-Toom data transforms verified over Z for every canonical basis vector: F(4,3) 1D B^T_6 (6->6, exact Lavin & Gray matrix), F(2x2,3x3) 2D B^T_4 kron B^T_4 (16->16), and F(6,3) 1D B^T_8 (8->8, exact Cook-Toom at {0, +-1, +-2, +-1/2, inf}). Constant doublings (2x, 4x, ...) are charged honestly as explicit add ops (zero free scaling).
- **Verifier theorem:** `RaceToZero.Families.ArithmeticCircuit.checkLinearDAG_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Exact integer add/sub op count only; excludes downstream Hadamard elementwise products, rational rescaling denominators (1/24, 1/360), floating-point rounding, and GPU register pressure. Note: ML117-3 replays F(6,3) 1D (not 2D 64x64) to stay fast inside unmodified Lean 4.14.0.

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Exact additions and subtractions (add/sub DAG ops)`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status |
|---|---|---:|---:|---:|---|
| `ML117-1` | `num_inputs=6, num_outputs=6, max_ops=70, max_l1=18` | `38` | `21` | `Unproved` | `HEADROOM_UNKNOWN` |
| `ML117-2` | `num_inputs=16, num_outputs=16, max_ops=74, max_l1=12` | `42` | `32` | `Unproved` | `HEADROOM_UNKNOWN` |
| `ML117-3` | `num_inputs=8, num_outputs=8, max_ops=188, max_l1=58` | `156` | `57` | `Unproved` | `HEADROOM_UNKNOWN` |
| **Total** | | **`236`** | **`110`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML117/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML117/v1/reference.sbean
```
