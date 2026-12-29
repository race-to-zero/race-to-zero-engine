# I04 (v1) — Palette assignment

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.ComparatorNetwork.checkSort01_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Sum of arithmetic and comparisons over the full RGB cube`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `I04-1` | `6` | `5` | `open` |
| `I04-2` | `10` | `9` | `open` |
| `I04-3` | `15` | `13` | `open` |
| **Total** | **`31`** | **`27`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/I04/v1/reference.sbean
python3 -m checkers.replay --input challenges/I04/v1/reference.sbean
```
