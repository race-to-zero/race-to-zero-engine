# CL03 (v1) — Signed single-source paths

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.GraphDP.checkBellmanFordCert_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Signed edge relaxations`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `CL03-1` | `15` | `15` | `potentially_verifier_limited` |
| `CL03-2` | `3` | `3` | `potentially_verifier_limited` |
| `CL03-3` | `7` | `7` | `potentially_verifier_limited` |
| **Total** | **`25`** | **`25`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/CL03/v1/reference.sbean
python3 -m checkers.replay --input challenges/CL03/v1/reference.sbean
```
