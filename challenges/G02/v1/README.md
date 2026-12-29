# G02 (v1) — Weighted shortest paths

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.GraphDP.checkShortestPathCert_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Index and value block reads under a fixed cache and preprocessing budget`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `G02-1` | `18` | `18` | `potentially_verifier_limited` |
| `G02-2` | `25` | `25` | `potentially_verifier_limited` |
| `G02-3` | `27` | `27` | `potentially_verifier_limited` |
| **Total** | **`70`** | **`70`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/G02/v1/reference.sbean
python3 -m checkers.replay --input challenges/G02/v1/reference.sbean
```
