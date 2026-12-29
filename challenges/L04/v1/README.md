# L04 (v1) — Bank-aware tile layout

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.PermutationCache.checkPermCache_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Serial service rounds under the published bank model`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `L04-1` | `59` | `31` | `open` |
| `L04-2` | `88` | `33` | `open` |
| `L04-3` | `117` | `43` | `open` |
| **Total** | **`264`** | **`107`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/L04/v1/reference.sbean
python3 -m checkers.replay --input challenges/L04/v1/reference.sbean
```
