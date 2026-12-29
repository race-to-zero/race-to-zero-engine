# G08 (v1) — Minimum spanning forest

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.GraphDP.checkMSTCert_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Comparisons under fixed arithmetic and storage limits`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `G08-1` | `10` | `10` | `potentially_verifier_limited` |
| `G08-2` | `10` | `10` | `potentially_verifier_limited` |
| `G08-3` | `27` | `27` | `potentially_verifier_limited` |
| **Total** | **`47`** | **`47`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/G08/v1/reference.sbean
python3 -m checkers.replay --input challenges/G08/v1/reference.sbean
```
