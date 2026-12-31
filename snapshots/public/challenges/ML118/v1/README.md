# ML118 (v1) — Shared-operand Q/K/V fused GEMM bilinear rank (<2,2,9>, <2,3,6>, <3,3,6>)

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `mathematical_subproblem`
- **Lifecycle / Headroom status:** `open` / `HEADROOM_UNKNOWN`
- **Executable scope:** Exact non-commutative integer bilinear 3-tensor decompositions over Z/Q (denom>=1) for strictly non-isomorphic Q/K/V stacked tensors: (2,2,3)x3 = <2,2,9> (n_a=4,n_b=18,n_c=18, 36->32 vs sep 33), (2,3,2)x3 = <2,3,6> (n_a=6,n_b=18,n_c=12, 36->30 vs sep 33), and (3,3,2)x3 = <3,3,6> (n_a=9,n_b=18,n_c=18, 54->45, open below <=40). Sorted mode triples (4,18,18), (6,12,18), and (9,18,18) are unique across open_races.json; omits (2,2,2)x3 (ML004-2, zero cross-QKV gain) and (2,2,1)x3 (mode-swap of ML002-1). Forward-only bilinear rank; requires_backward=false -- does not certify training backward gradients (dX, dW_Q, dW_K, dW_V) or FP16/BF16 numerical stability.
- **Headroom note:** Open for algorithmic discovery; neither a tight Lean lower bound nor a strictly better valid candidate has been established yet.
- **Verifier theorem:** `RaceToZero.Families.BilinearTensor.checkBilinearTensor_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Exact integer/rational non-commutative forward Q/K/V projection rank only; does not cover backward gradients, addition latency, register pressure, or floating-point rounding.

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Bilinear multiplications (tensor rank R)`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML118-1` | `n_a=4, n_b=18, n_c=18, max_rank=36, max_add_ops=122, max_denom=1000, num_entries=36` | `36` | `32` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML118-2` | `n_a=6, n_b=18, n_c=12, max_rank=36, max_add_ops=194, max_denom=1000, num_entries=36` | `36` | `30` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML118-3` | `n_a=9, n_b=18, n_c=18, max_rank=54, max_add_ops=267, max_denom=1000, num_entries=54` | `54` | `45` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| **Total** | | **`126`** | **`107`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** | **`yes`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML118/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML118/v1/reference.sbean
```
