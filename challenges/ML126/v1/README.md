# ML126 (v1) — Group-quantized INT2 GEMV with shared zero-point circuits

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `mathematical_subproblem`
- **Lifecycle / Headroom status:** `open` / `HEADROOM_UNKNOWN`
- **Executable scope:** Exact shift-add linear DAG synthesis (add, sub, neg, shl) for affine group-quantized weight matrices W[i,j] = s_g * (q[i,j] - z_g) with unsigned INT2 q in {0..3}, shared per-group zero-point z_g, and per-group scale s_g across all output rows: 12x16 (G=4), 16x24 (G=8), and 12x32 (G=8, width 32). Enforces exact equality for all inputs over Z, bounded circuit depth, and bounded intermediate L1 norm.
- **Headroom note:** Open for algorithmic discovery; neither a tight Lean lower bound nor a strictly better valid candidate has been established yet.
- **Verifier theorem:** `RaceToZero.Families.QuantizedLinear.checkQuantLinearDAG_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Exact integer shift-add op count for fixed affine group-quantized matrices up to width 32 only; excludes bit-unpacking instructions, activation quantization error, and GPU kernel throughput.

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Shift-add operations`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML126-1` | `max_depth=27, max_ops=219, n_in=16, n_out=12, max_l1_norm=36, max_shift=6, nnz=144` | `187` | `126` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML126-2` | `max_depth=32, max_ops=491, n_in=24, n_out=16, max_l1_norm=86, max_shift=6, nnz=269` | `459` | `244` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML126-3` | `max_depth=37, max_ops=430, n_in=32, n_out=12, max_l1_norm=75, max_shift=6, nnz=276` | `398` | `257` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| **Total** | | **`1044`** | **`627`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** | **`yes`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML126/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML126/v1/reference.sbean
```
