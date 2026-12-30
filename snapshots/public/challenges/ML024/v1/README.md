# ML024 (v1) — Sliding-window attention

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Lifecycle / Headroom status:** `optimal` / `PROVEN_OPTIMAL`
- **Executable scope:** Exact lower-band sliding-window attention mask tiling for 14x14 (bw=4), 18x18 (bw=5), and 22x22 (bw=6) contrasting fixed 4x4 block tiling against tight bounded-tile covers.
- **Headroom note:** All 3 cases formally proved optimal in pure core Lean 4.14.0 (upper = lower = 247). Shipped reference earns 0 pts; archived and excluded from bot search.
- **Verifier theorem:** `RaceToZero.Families.ExactTilingSchedule.checkExactMaskCover_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Discrete tile-area cover plan only (tile_plan_only); does not verify floating-point softmax or GPU kernel latency.
- **Lower-bound replay:** `cd checkers/lean && lake build RaceToZero.LowerBoundCerts && python3 check_axioms.py` (shipped reference earns `0` pts; archived and excluded from bot search)

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Covered attention tile slots`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML024-1` | `rows=14, cols=14, band_width=4, max_tiles=30, mask_mode=lower_band` | `92` | `50` | `50` | `PROVEN_OPTIMAL` | `no` |
| `ML024-2` | `rows=18, cols=18, band_width=5, max_tiles=34, mask_mode=lower_band` | `124` | `80` | `80` | `PROVEN_OPTIMAL` | `no` |
| `ML024-3` | `rows=22, cols=22, band_width=6, max_tiles=38, mask_mode=lower_band` | `212` | `117` | `117` | `PROVEN_OPTIMAL` | `no` |
| **Total** | | **`428`** | **`247`** | **`247`** | **`PROVEN_OPTIMAL`** | **`no`** |

## Formally Verified Lower-Bound Theorems

- `ML024-1` (`>= 50`): `RaceToZero.Families.ExactTilingLowerBound.exactTiling_lowerBand_cost_ge_activeCells`
- `ML024-2` (`>= 80`): `RaceToZero.Families.ExactTilingLowerBound.exactTiling_lowerBand_cost_ge_activeCells`
- `ML024-3` (`>= 117`): `RaceToZero.Families.ExactTilingLowerBound.exactTiling_lowerBand_cost_ge_activeCells`

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML024/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML024/v1/reference.sbean
```
