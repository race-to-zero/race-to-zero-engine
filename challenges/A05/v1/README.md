# A05 (v1) — Decode with a paged KV cache

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.PermutationCache.checkPermCache_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`KV and scratch block transfers`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `A05-1` | `59` | `33` | `open` |
| `A05-2` | `88` | `33` | `open` |
| `A05-3` | `117` | `43` | `open` |
| **Total** | **`264`** | **`109`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/A05/v1/reference.sbean
python3 -m checkers.replay --input challenges/A05/v1/reference.sbean
```
