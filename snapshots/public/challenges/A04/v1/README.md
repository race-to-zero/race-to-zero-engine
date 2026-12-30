# A04 (v1) — Packed document attention

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Lifecycle / Headroom status:** `optimal` / `PROVEN_OPTIMAL`
- **Executable scope:** Discrete 2D exact mask-cover tiling schedule over frozen 8x8, 12x12, and 16x16 explicit document-block masks (max_tiles = 16, 24, 32). Minimizes total tile slots; does not verify floating-point attention kernel equivalence.
- **Headroom note:** All 3 cases formally proved optimal in pure core Lean 4.14.0 (upper = lower = 90). Shipped reference earns 0 pts; archived and excluded from bot search.
- **Verifier theorem:** `RaceToZero.Families.ExactTilingSchedule.checkExactMaskCover_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Exact discrete work-slot/tile-schedule contract only; does not prove floating-point kernel numerical equivalence.
- **Lower-bound replay:** `cd checkers/lean && lake build RaceToZero.LowerBoundCerts && python3 check_axioms.py` (shipped reference earns `0` pts; archived and excluded from bot search)

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Padded score slots under a fixed permutation budget`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `A04-1` | `rows=8, cols=8, max_tiles=16, mask_mode=explicit` | `64` | `32` | `20` | `PROVEN_OPTIMAL` | `no` |
| `A04-2` | `rows=12, cols=12, max_tiles=24, mask_mode=explicit` | `144` | `48` | `30` | `PROVEN_OPTIMAL` | `no` |
| `A04-3` | `rows=16, cols=16, max_tiles=32, mask_mode=explicit` | `256` | `64` | `40` | `PROVEN_OPTIMAL` | `no` |
| **Total** | | **`464`** | **`144`** | **`90`** | **`PROVEN_OPTIMAL`** | **`no`** |

## Formally Verified Lower-Bound Theorems

- `A04-1` (`>= 20`): `RaceToZero.Families.ExactTilingLowerBound.exactTiling_explicit_cost_ge_activeCells`
- `A04-2` (`>= 30`): `RaceToZero.Families.ExactTilingLowerBound.exactTiling_explicit_cost_ge_activeCells`
- `A04-3` (`>= 40`): `RaceToZero.Families.ExactTilingLowerBound.exactTiling_explicit_cost_ge_activeCells`

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/A04/v1/reference.sbean
python3 -m checkers.replay --input challenges/A04/v1/reference.sbean
```
