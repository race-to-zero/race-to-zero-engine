# CL13 (v1) — Stable integer sorting

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 stable sorting network competition verified in pure core Lean 4.14.0 (`RaceToZero.Families.ComparatorNetwork.checkStableSortNet_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Width `N` | Bubble Baseline | Odd-Even Reference Floor | Search Space |
|---|---:|---:|---:|---|
| `CL13-1` | `8` | `28` | `22` | `open` |
| `CL13-2` | `10` | `45` | `35` | `open` |
| `CL13-3` | `12` | `66` | `47` | `open` |
| **Total** | | **`139`** | **`104`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/CL13/v1/reference.sbean
python3 -m checkers.replay --input challenges/CL13/v1/reference.sbean
```
