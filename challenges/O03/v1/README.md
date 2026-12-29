# O03 (v1) — Merge two sorted runs

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.ComparatorNetwork.checkMergeSortedRunsDepth_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Compare-exchanges at fixed depth`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `O03-1` | `5` | `3` | `open` |
| `O03-2` | `13` | `9` | `open` |
| `O03-3` | `33` | `25` | `open` |
| **Total** | **`51`** | **`37`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/O03/v1/reference.sbean
python3 -m checkers.replay --input challenges/O03/v1/reference.sbean
```
