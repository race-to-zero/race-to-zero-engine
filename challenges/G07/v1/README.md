# G07 (v1) — Maximal independent set

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.PermutationCache.checkPermCache_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Index and value block reads under a fixed cache and preprocessing budget`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `G07-1` | `59` | `31` | `open` |
| `G07-2` | `88` | `33` | `open` |
| `G07-3` | `117` | `43` | `open` |
| **Total** | **`264`** | **`107`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/G07/v1/reference.sbean
python3 -m checkers.replay --input challenges/G07/v1/reference.sbean
```
