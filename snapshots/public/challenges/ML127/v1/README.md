# ML127 (v1) — Exact MXFP4/FP3 block-scale dequantization and Hadamard sign-butterfly bit circuits

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `mathematical_subproblem`
- **Lifecycle / Headroom status:** `open` / `HEADROOM_UNKNOWN`
- **Executable scope:** Exact straight-line Boolean gate synthesis (cost_mode=total) verified exhaustively across all 2^N inputs (N=6, 7, 8): (1) MXFP4 E2M1 1-bit block-scale dequant + rotated sign (6->6), (2) MXFP4 E2M1 2-bit block-scale barrel shift + rotated sign (7->8), and (3) 2-lane FP3 E1M1 aligned magnitude sum + WHT sign butterfly + overflow flag (8->8). Zero truncation on all scaled integer magnitudes. Strictly distinct from ML038 (4/5/6-input NVFP4 2x2 mantissa multiply, nonlinear cost) and Q02 (leading-one exponent encoder). Bit-level exact micro-circuit; requires_backward=false -- does not cover wide (>16-bit) FP8/BF16 datapaths or hardware latency.
- **Headroom note:** Open for algorithmic discovery; neither a tight Lean lower bound nor a strictly better valid candidate has been established yet.
- **Verifier theorem:** `RaceToZero.Families.BitwiseCircuit.checkBitDAG_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Exact discrete Boolean gate count over N=6..8 input bits only; does not cover wider floating-point accumulators, backward gradients, or ASIC/GPU timing.

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Total Boolean gate count (AND/OR/XOR/NOT/CONST)`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML127-1` | `num_inputs=6, max_ops=108, cost_mode=total, num_outputs=6` | `92` | `27` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML127-2` | `num_inputs=7, max_ops=214, cost_mode=total, num_outputs=8` | `198` | `40` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML127-3` | `num_inputs=8, max_ops=197, cost_mode=total, num_outputs=8` | `181` | `23` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| **Total** | | **`471`** | **`90`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** | **`yes`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML127/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML127/v1/reference.sbean
```
