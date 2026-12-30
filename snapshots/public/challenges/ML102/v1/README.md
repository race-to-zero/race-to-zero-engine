# ML102 (v1) — Direct-sum matrix-product tensor rank (2x<2,2,2>, <2,3,2>+<2,2,3>, 3x<2,2,2>)

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `mathematical_subproblem`
- **Lifecycle / Headroom status:** `open` / `HEADROOM_UNKNOWN`
- **Executable scope:** Exact integer bilinear tensor decompositions for disjoint-operand direct-sum matrix multiplications: <2,2,2>+<2,2,2> (naive 16 -> 14), <2,3,2>+<2,2,3> (naive 24 -> 22), and <2,2,2>+<2,2,2>+<2,2,2> (naive 24 -> 21). All operands A_i, B_i and outputs C_i are strictly disjoint. Directly targets Strassen direct-sum non-additivity without duplicating ML078-3 (<4,4,4>).
- **Headroom note:** Open for algorithmic discovery; neither a tight Lean lower bound nor a strictly better valid candidate has been established yet.
- **Verifier theorem:** `RaceToZero.Families.BilinearTensor.checkBilinearTensor_sound` (pure core Lean 4.14.0, standard axioms only)

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Bilinear multiplications (tensor rank R)`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML102-1` | `n_a=8, n_b=8, n_c=8, max_rank=16, max_add_ops=164, max_denom=1000, num_entries=16` | `16` | `14` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML102-2` | `n_a=10, n_b=12, n_c=10, max_rank=24, max_add_ops=170, max_denom=1000, num_entries=24` | `24` | `22` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML102-3` | `n_a=12, n_b=12, n_c=12, max_rank=24, max_add_ops=182, max_denom=1000, num_entries=24` | `24` | `21` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| **Total** | | **`64`** | **`57`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** | **`yes`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML102/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML102/v1/reference.sbean
```
