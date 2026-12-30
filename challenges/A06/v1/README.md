# A06 (v1) — Attention with a fixed block mask

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Lifecycle / Headroom status:** `optimal` / `PROVEN_OPTIMAL`
- **Executable scope:** Discrete 2D exact mask-cover tiling schedule over frozen 8x8 (band 4), 12x12 (band 6), and 16x16 (band 8) lower-band masks (max_tiles = 16, 24, 32). Minimizes total tile slots; does not verify floating-point attention kernel equivalence.
- **Headroom note:** All 3 cases formally proved optimal in pure core Lean 4.14.0 (upper = lower = 183). Shipped reference earns 0 pts; archived and excluded from bot search.
- **Verifier theorem:** `RaceToZero.Families.ExactTilingSchedule.checkExactMaskCover_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Exact discrete work-slot/tile-schedule contract only; does not prove floating-point kernel numerical equivalence.
- **Lower-bound replay:** `cd checkers/lean && lake build RaceToZero.LowerBoundCerts && python3 check_axioms.py` (shipped reference earns `0` pts; archived and excluded from bot search)

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Dense scalar products after tiling`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `A06-1` | `rows=8, cols=8, band_width=4, max_tiles=16, mask_mode=lower_band` | `64` | `44` | `26` | `PROVEN_OPTIMAL` | `no` |
| `A06-2` | `rows=12, cols=12, band_width=6, max_tiles=24, mask_mode=lower_band` | `144` | `84` | `57` | `PROVEN_OPTIMAL` | `no` |
| `A06-3` | `rows=16, cols=16, band_width=8, max_tiles=32, mask_mode=lower_band` | `256` | `136` | `100` | `PROVEN_OPTIMAL` | `no` |
| **Total** | | **`464`** | **`264`** | **`183`** | **`PROVEN_OPTIMAL`** | **`no`** |

## Formally Verified Lower-Bound Theorems

- `A06-1` (`>= 26`): `RaceToZero.Families.ExactTilingLowerBound.exactTiling_lowerBand_cost_ge_activeCells`
- `A06-2` (`>= 57`): `RaceToZero.Families.ExactTilingLowerBound.exactTiling_lowerBand_cost_ge_activeCells`
- `A06-3` (`>= 100`): `RaceToZero.Families.ExactTilingLowerBound.exactTiling_lowerBand_cost_ge_activeCells`

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/A06/v1/reference.sbean
python3 -m checkers.replay --input challenges/A06/v1/reference.sbean
```
