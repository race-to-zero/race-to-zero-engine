# ML120 (v1) — Structured 2:4 sparse GEMM exact linear recombination circuits

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `mathematical_subproblem`
- **Lifecycle / Headroom status:** `open` / `HEADROOM_UNKNOWN`
- **Executable scope:** Exact integer add/sub DAG synthesis for fixed Ampere-style 2:4 structured-sparse weight matrices (every row has exactly 2 nonzeros in every 4-column group, with correlated overlapping pair supports across output channels): 12x16 (G=4, {-1,+1}), 16x20 (G=5, {-2,-1,+1,+2}), and 16x24 (G=6, {-2,-1,+1,+2}). Minimizes exact additions/subtractions with bounded register L1 norm (overflow freedom).
- **Headroom note:** Open for algorithmic discovery; neither a tight Lean lower bound nor a strictly better valid candidate has been established yet.
- **Verifier theorem:** `RaceToZero.Families.ArithmeticCircuit.checkLinearDAGWitness_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Exact integer add/sub DAG cost for fixed 2:4 masks only; excludes sparse metadata decoding hardware, floating-point rounding, and GPU Tensor Core kernel throughput.

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Exact additions and subtractions (add/sub DAG ops)`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML120-1` | `num_inputs=16, max_ops=116, max_l1=16, num_outputs=12` | `84` | `54` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML120-2` | `num_inputs=20, max_ops=255, max_l1=25, num_outputs=16` | `223` | `132` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML120-3` | `num_inputs=24, max_ops=304, max_l1=29, num_outputs=16` | `272` | `158` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| **Total** | | **`579`** | **`344`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** | **`yes`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML120/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML120/v1/reference.sbean
```
