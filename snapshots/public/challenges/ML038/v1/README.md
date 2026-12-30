# ML038 (v1) — NVFP4 block-scaled arithmetic

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `mathematical_subproblem`
- **Lifecycle / Headroom status:** `open` / `HEADROOM_UNKNOWN`
- **Executable scope:** Exact Boolean arithmetic circuits (multiplicative complexity: AND/OR count) for NVFP4-style 2x2 mantissa multiply, scale-gated multiply, and dual-lane dot-accumulate over 4, 5, and 6 inputs. Strictly above Boyar-Peralta GF(2) ANF degree-1 lower bound.
- **Headroom note:** Open for algorithmic discovery; neither a tight Lean lower bound nor a strictly better valid candidate has been established yet.
- **Verifier theorem:** `RaceToZero.Families.BitwiseCircuit.checkBitDAG_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Exact discrete Boolean gate multiplicative complexity only; does not cover full hardware tensor-core FP4 accumulator timing or rounding.

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Nonlinear gates (AND + OR)`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML038-1` | `num_inputs=4, max_ops=64, cost_mode=nonlinear, num_outputs=4` | `9` | `6` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML038-2` | `num_inputs=5, max_ops=64, cost_mode=nonlinear, num_outputs=4` | `14` | `10` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML038-3` | `num_inputs=6, max_ops=64, cost_mode=nonlinear, num_outputs=4` | `13` | `10` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| **Total** | | **`36`** | **`26`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** | **`yes`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML038/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML038/v1/reference.sbean
```
