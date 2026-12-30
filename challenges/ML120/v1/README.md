# ML120 (v1) -- Structured 2:4 sparse GEMM exact linear recombination circuits

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `mathematical_subproblem`
- **Status:** `review` / `draft` (staged for maintainer review; NOT yet in `open_races.json`)
- **Executable scope:** Exact integer add/sub DAG synthesis for fixed Ampere-style 2:4 structured-sparse weight matrices (every row has exactly 2 nonzeros in every 4-column group, with correlated overlapping pair supports across output channels): 12x16 (G=4, {-1,+1}), 16x20 (G=5, {-2,-1,+1,+2}), and 16x24 (G=6, {-2,-1,+1,+2}). Minimizes exact additions/subtractions with bounded register L1 norm (overflow freedom).
- **Verifier theorem:** `RaceToZero.Families.ArithmeticCircuit.checkLinearDAGWitness_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Exact integer add/sub DAG cost for fixed 2:4 masks only; excludes sparse metadata decoding hardware, floating-point rounding, and GPU Tensor Core kernel throughput.

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Exact additions and subtractions (add/sub DAG ops)`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status |
|---|---|---:|---:|---:|---|
| `ML120-1` | `num_inputs=16, num_outputs=12, groups_24=4, nnz=96, max_ops=116, max_l1=16` | `84` | `54` | `Unproved` | `HEADROOM_UNKNOWN` |
| `ML120-2` | `num_inputs=20, num_outputs=16, groups_24=5, nnz=160, max_ops=255, max_l1=25` | `223` | `132` | `Unproved` | `HEADROOM_UNKNOWN` |
| `ML120-3` | `num_inputs=24, num_outputs=16, groups_24=6, nnz=192, max_ops=304, max_l1=29` | `272` | `158` | `Unproved` | `HEADROOM_UNKNOWN` |
| **Total** | | **`579`** | **`344`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML120/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML120/v1/reference.sbean
```
