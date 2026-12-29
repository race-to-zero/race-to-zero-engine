# CL13 (v1) — Stable integer sorting

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.GraphDP.checkStableSortCert_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Digit-pass element reads/writes and histogram updates`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `CL13-1` | `8` | `8` | `potentially_verifier_limited` |
| `CL13-2` | `12` | `12` | `potentially_verifier_limited` |
| `CL13-3` | `16` | `16` | `potentially_verifier_limited` |
| **Total** | **`36`** | **`36`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/CL13/v1/reference.sbean
python3 -m checkers.replay --input challenges/CL13/v1/reference.sbean
```
