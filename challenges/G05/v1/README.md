# G05 (v1) — Triangle counting

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.GraphDP.checkTriangleCountCert_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Comparisons under fixed arithmetic and storage limits`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `G05-1` | `4` | `4` | `potentially_verifier_limited` |
| `G05-2` | `16` | `16` | `potentially_verifier_limited` |
| `G05-3` | `28` | `28` | `potentially_verifier_limited` |
| **Total** | **`48`** | **`48`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/G05/v1/reference.sbean
python3 -m checkers.replay --input challenges/G05/v1/reference.sbean
```
