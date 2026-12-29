# CL01 (v1) — Shortest route between two points

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.GraphDP.checkShortestPathCert_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Edge relaxations and priority-queue pops`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `CL01-1` | `23` | `23` | `potentially_verifier_limited` |
| `CL01-2` | `31` | `31` | `potentially_verifier_limited` |
| `CL01-3` | `34` | `34` | `potentially_verifier_limited` |
| **Total** | **`88`** | **`88`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/CL01/v1/reference.sbean
python3 -m checkers.replay --input challenges/CL01/v1/reference.sbean
```
