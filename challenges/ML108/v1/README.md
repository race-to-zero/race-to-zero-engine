# ML108 (v1) — W4A8 / W2A16 asymmetric bit-plane linear circuits (8x8, 12x12, 16x16)

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `mathematical_subproblem`
- **Lifecycle / Headroom status:** `open` / `HEADROOM_UNKNOWN`
- **Executable scope:** Exact shift-add linear multiplication DAGs (add/sub/neg/shl) for asymmetric multi-bit-plane quantized matrices: 8x8 W2A16 structured asymmetric with per-row scale/zero-point, 12x12 W4A8 correlated asymmetric motifs, and 16x16 mixed W2/W4A8 multi-scale rows (weights spanning [-13..19], bounded shift<=6, depth, and intermediate L1 norm).
- **Headroom note:** Open for algorithmic discovery; neither a tight Lean lower bound nor a strictly better valid candidate has been established yet.
- **Verifier theorem:** `RaceToZero.Families.QuantizedLinear.checkQuantLinearDAG_sound` (pure core Lean 4.14.0, standard axioms only)

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Exact shift-add DAG operations (add/sub/shl/neg)`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML108-1` | `max_depth=16, max_ops=132, n_in=8, n_out=8, max_l1_norm=54, max_shift=4, nnz=47` | `100` | `69` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML108-2` | `max_depth=18, max_ops=372, n_in=12, n_out=12, max_l1_norm=90, max_shift=4, nnz=88` | `340` | `102` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML108-3` | `max_depth=16, max_ops=342, n_in=16, n_out=16, max_l1_norm=106, max_shift=4, nnz=92` | `310` | `146` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| **Total** | | **`750`** | **`317`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** | **`yes`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML108/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML108/v1/reference.sbean
```
