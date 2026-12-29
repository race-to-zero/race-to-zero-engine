# A04 (v1) — Packed document attention

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

> **Scope:** Exact discrete work-slot/tile-schedule contract only; does not prove floating-point kernel numerical equivalence.

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.ExactTilingSchedule.checkExactMaskCover_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Padded score slots under a fixed permutation budget`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `A04-1` | `64` | `32` | `open` |
| `A04-2` | `144` | `48` | `open` |
| `A04-3` | `256` | `64` | `open` |
| **Total** | **`464`** | **`144`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/A04/v1/reference.sbean
python3 -m checkers.replay --input challenges/A04/v1/reference.sbean
```
