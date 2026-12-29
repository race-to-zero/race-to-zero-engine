# L03 (v1) — Warp lane broadcast

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.PermutationCache.checkPermCache_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Shuffle instructions at fixed register count`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `L03-1` | `59` | `30` | `open` |
| `L03-2` | `88` | `33` | `open` |
| `L03-3` | `117` | `43` | `open` |
| **Total** | **`264`** | **`106`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/L03/v1/reference.sbean
python3 -m checkers.replay --input challenges/L03/v1/reference.sbean
```
