# CL02 (v1) — All-pairs shortest paths

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.GraphDP.checkAPSPCert_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Edge relaxations or min-plus multiply-adds`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `CL02-1` | `28` | `28` | `potentially_verifier_limited` |
| `CL02-2` | `75` | `75` | `potentially_verifier_limited` |
| `CL02-3` | `114` | `114` | `potentially_verifier_limited` |
| **Total** | **`217`** | **`217`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/CL02/v1/reference.sbean
python3 -m checkers.replay --input challenges/CL02/v1/reference.sbean
```
