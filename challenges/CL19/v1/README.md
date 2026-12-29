# CL19 (v1) — Edit distance

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.GraphDP.checkOptimalEditDistanceCert_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`DP cell evaluations or bit-vector ops`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `CL19-1` | `2` | `2` | `potentially_verifier_limited` |
| `CL19-2` | `3` | `3` | `potentially_verifier_limited` |
| `CL19-3` | `6` | `6` | `potentially_verifier_limited` |
| **Total** | **`11`** | **`11`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/CL19/v1/reference.sbean
python3 -m checkers.replay --input challenges/CL19/v1/reference.sbean
```
