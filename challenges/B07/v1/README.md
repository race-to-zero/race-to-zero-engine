# B07 (v1) — Object detection suppression

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.ComparatorNetwork.checkTopKCert_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Comparisons under fixed arithmetic and storage limits`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `B07-1` | `18` | `15` | `open` |
| `B07-2` | `30` | `25` | `open` |
| `B07-3` | `42` | `35` | `open` |
| **Total** | **`90`** | **`75`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/B07/v1/reference.sbean
python3 -m checkers.replay --input challenges/B07/v1/reference.sbean
```
