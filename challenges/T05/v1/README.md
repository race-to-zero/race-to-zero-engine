# T05 (v1) — Shared KV prefix reuse

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.PermutationCache.checkPermCache_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Modelled slow-memory block transfers under fixed cache and recomputation limits`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `T05-1` | `59` | `30` | `open` |
| `T05-2` | `88` | `33` | `open` |
| `T05-3` | `117` | `43` | `open` |
| **Total** | **`264`** | **`106`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/T05/v1/reference.sbean
python3 -m checkers.replay --input challenges/T05/v1/reference.sbean
```
