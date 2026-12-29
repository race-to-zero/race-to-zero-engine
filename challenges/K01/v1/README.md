# K01 (v1) — Tree ensemble inference

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.ComparatorNetwork.checkSort01Cert_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Comparisons under fixed arithmetic and storage limits`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `K01-1` | `28` | `19` | `open` |
| `K01-2` | `66` | `41` | `open` |
| `K01-3` | `120` | `63` | `open` |
| **Total** | **`214`** | **`123`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/K01/v1/reference.sbean
python3 -m checkers.replay --input challenges/K01/v1/reference.sbean
```
