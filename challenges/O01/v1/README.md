# O01 (v1) — Median filter network

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.ComparatorNetwork.checkMedian01_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Compare-exchanges`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `O01-1` | `10` | `8` | `open` |
| `O01-2` | `15` | `11` | `open` |
| `O01-3` | `21` | `15` | `open` |
| **Total** | **`46`** | **`34`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/O01/v1/reference.sbean
python3 -m checkers.replay --input challenges/O01/v1/reference.sbean
```
