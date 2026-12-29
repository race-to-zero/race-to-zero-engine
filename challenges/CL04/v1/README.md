# CL04 (v1) — Maximum flow

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.GraphDP.checkMaxFlowMinCutCert_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Residual-edge inspections and augmentations/pushes`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `CL04-1` | `9` | `9` | `potentially_verifier_limited` |
| `CL04-2` | `10` | `10` | `potentially_verifier_limited` |
| `CL04-3` | `12` | `12` | `potentially_verifier_limited` |
| **Total** | **`31`** | **`31`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/CL04/v1/reference.sbean
python3 -m checkers.replay --input challenges/CL04/v1/reference.sbean
```
