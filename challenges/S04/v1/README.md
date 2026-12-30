# S04 (v1) — Short causal convolution

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Lifecycle / Headroom status:** `optimal` / `PROVEN_OPTIMAL`
- **Executable scope:** Discrete 2D exact lower-band tiling schedule for short causal convolution windows (8x8 bw=3, 12x12 bw=4, 16x16 bw=5; max_tiles = 16, 24, 32). Does not verify FP32 conv forward/backward.
- **Headroom note:** All 3 cases formally proved optimal in pure core Lean 4.14.0 (upper = lower = 133). Shipped reference earns 0 pts; archived and excluded from bot search.
- **Verifier theorem:** `RaceToZero.Families.ExactTilingSchedule.checkExactMaskCover_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Exact discrete work-slot/tile-schedule contract only; does not prove floating-point kernel numerical equivalence.
- **Lower-bound replay:** `cd checkers/lean && lake build RaceToZero.LowerBoundCerts && python3 check_axioms.py` (shipped reference earns `0` pts; archived and excluded from bot search)

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Input tile reads under a buffer limit`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `S04-1` | `rows=8, cols=8, band_width=3, max_tiles=16, mask_mode=lower_band` | `64` | `40` | `21` | `PROVEN_OPTIMAL` | `no` |
| `S04-2` | `rows=12, cols=12, band_width=4, max_tiles=24, mask_mode=lower_band` | `144` | `90` | `42` | `PROVEN_OPTIMAL` | `no` |
| `S04-3` | `rows=16, cols=16, band_width=5, max_tiles=32, mask_mode=lower_band` | `256` | `160` | `70` | `PROVEN_OPTIMAL` | `no` |
| **Total** | | **`464`** | **`290`** | **`133`** | **`PROVEN_OPTIMAL`** | **`no`** |

## Formally Verified Lower-Bound Theorems

- `S04-1` (`>= 21`): `RaceToZero.Families.ExactTilingLowerBound.exactTiling_lowerBand_cost_ge_activeCells`
- `S04-2` (`>= 42`): `RaceToZero.Families.ExactTilingLowerBound.exactTiling_lowerBand_cost_ge_activeCells`
- `S04-3` (`>= 70`): `RaceToZero.Families.ExactTilingLowerBound.exactTiling_lowerBand_cost_ge_activeCells`

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/S04/v1/reference.sbean
python3 -m checkers.replay --input challenges/S04/v1/reference.sbean
```
