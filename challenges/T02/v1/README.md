# T02 (v1) — Beam search expansion

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.ComparatorNetwork.checkTopKCert_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Comparisons under fixed arithmetic and storage limits`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `T02-1` | `22` | `18` | `open` |
| `T02-2` | `38` | `31` | `open` |
| `T02-3` | `54` | `44` | `open` |
| **Total** | **`114`** | **`93`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/T02/v1/reference.sbean
python3 -m checkers.replay --input challenges/T02/v1/reference.sbean
```
