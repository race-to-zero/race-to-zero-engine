# CL06 (v1) — Strongly connected components

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.GraphDP.checkSCCCert_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Directed edge scans and stack/index operations`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `CL06-1` | `2` | `2` | `potentially_verifier_limited` |
| `CL06-2` | `3` | `3` | `potentially_verifier_limited` |
| `CL06-3` | `4` | `4` | `potentially_verifier_limited` |
| **Total** | **`9`** | **`9`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/CL06/v1/reference.sbean
python3 -m checkers.replay --input challenges/CL06/v1/reference.sbean
```
