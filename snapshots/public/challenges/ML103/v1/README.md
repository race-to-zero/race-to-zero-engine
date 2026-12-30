# ML103 (v1) — Symmetric Gram/SYRK polarized bilinear form (3x3, 4x3, 4x4)

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `mathematical_subproblem`
- **Lifecycle / Headroom status:** `open` / `HEADROOM_UNKNOWN`
- **Executable scope:** IMPORTANT SEMANTIC NOTE: RaceToZero.Families.BilinearTensor quantifies over ALL distinct operand vectors (xA, xB) and cannot constrain xA = xB. ML103 therefore encodes the exact symmetric bilinear polarization tensor S(A,B) upper triangle: S_{i,i} = sum_k A_{i,k} B_{i,k} and S_{i,j} = sum_k (A_{i,k} B_{j,k} + A_{j,k} B_{i,k}) for i < j, which evaluates to diag(A*A^T) and 2*upper(A*A^T) when B = A. Baseline is the naive m^2*k bilinear expansion (27, 48, 64); shipped reference is the polarized m(m+1)/2*k decomposition (18, 30, 40) exploiting symmetry.
- **Headroom note:** Open for algorithmic discovery; neither a tight Lean lower bound nor a strictly better valid candidate has been established yet.
- **Verifier theorem:** `RaceToZero.Families.BilinearTensor.checkBilinearTensor_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Encodes the polarized symmetric bilinear form S(A,B) over distinct inputs A, B rather than a quadratic A=B-restricted form, because BilinearTensor.checkBilinearTensor_sound proves identity for all xA, xB.

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Bilinear multiplications (tensor rank R)`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML103-1` | `n_a=9, n_b=9, n_c=6, max_rank=27, max_add_ops=176, max_denom=1000, num_entries=27` | `27` | `18` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML103-2` | `n_a=12, n_b=12, n_c=10, max_rank=48, max_add_ops=220, max_denom=1000, num_entries=48` | `48` | `30` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML103-3` | `n_a=16, n_b=16, n_c=10, max_rank=64, max_add_ops=254, max_denom=1000, num_entries=64` | `64` | `40` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| **Total** | | **`139`** | **`88`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** | **`yes`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML103/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML103/v1/reference.sbean
```
