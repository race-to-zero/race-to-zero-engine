# ML109 (v1) — Fused Hadamard/Walsh rotation + exact quantized projection (N=8, 16, 32)

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `mathematical_subproblem`
- **Lifecycle / Headroom status:** `open` / `HEADROOM_UNKNOWN`
- **Executable scope:** Exact integer add/sub DAG factorization for fused Sylvester Hadamard orthogonal rotation followed by structured ternary quantized projection W = Q * H_N: 8x8 (N=8), 16x16 (N=16), and rectangular 8x32 down-projection (N=32 full rotation spanning all 32 frequency coordinates). Baseline is separate FWHT(N) + Q (with DCE); reference fuses the final butterfly stage with Q and applies pairwise CSE, strictly beating separate FWHT+Q under bounded L1 norm.
- **Headroom note:** Open for algorithmic discovery; neither a tight Lean lower bound nor a strictly better valid candidate has been established yet.
- **Verifier theorem:** `RaceToZero.Families.ArithmeticCircuit.checkLinearDAG_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Exact integer add/sub op count only; excludes final 1/sqrt(N) normalization scaling, quantization rounding error, and GPU kernel latency.

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Exact additions and subtractions (add/sub DAG ops)`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML109-1` | `num_inputs=8, max_ops=78, max_l1=32, num_outputs=8` | `46` | `33` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML109-2` | `num_inputs=16, max_ops=155, max_l1=48, num_outputs=16` | `123` | `93` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML109-3` | `num_inputs=32, max_ops=232, max_l1=80, num_outputs=8` | `200` | `138` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| **Total** | | **`369`** | **`264`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** | **`yes`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML109/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML109/v1/reference.sbean
```
