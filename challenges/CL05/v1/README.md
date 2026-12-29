# CL05 (v1) — Maximum bipartite matching

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.GraphDP.checkBipartiteMatchingCert_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Alternating-edge inspections`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `CL05-1` | `4` | `4` | `potentially_verifier_limited` |
| `CL05-2` | `5` | `5` | `potentially_verifier_limited` |
| `CL05-3` | `6` | `6` | `potentially_verifier_limited` |
| **Total** | **`15`** | **`15`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/CL05/v1/reference.sbean
python3 -m checkers.replay --input challenges/CL05/v1/reference.sbean
```
