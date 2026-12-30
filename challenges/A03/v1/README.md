# A03 (v1) — Window plus prefix attention

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Lifecycle / Headroom status:** `optimal` / `PROVEN_OPTIMAL`
- **Executable scope:** Discrete 2D exact mask-cover tiling schedule for prefix-plus-window causal masks (8x8, 12x12, 16x16; max_tiles = 16, 24, 32). Does not verify FP32 attention forward/backward.
- **Headroom note:** All 3 cases formally proved optimal in pure core Lean 4.14.0 (upper = lower = 157). Shipped reference earns 0 pts; archived and excluded from bot search.
- **Verifier theorem:** `RaceToZero.Families.ExactTilingSchedule.checkExactMaskCover_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Exact discrete work-slot/tile-schedule contract only; does not prove floating-point kernel numerical equivalence.
- **Lower-bound replay:** `cd checkers/lean && lake build RaceToZero.LowerBoundCerts && python3 check_axioms.py` (shipped reference earns `0` pts; archived and excluded from bot search)

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Padded score slots evaluated`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `A03-1` | `rows=8, cols=8, max_tiles=16, mask_mode=explicit` | `64` | `44` | `26` | `PROVEN_OPTIMAL` | `no` |
| `A03-2` | `rows=12, cols=12, max_tiles=24, mask_mode=explicit` | `144` | `96` | `50` | `PROVEN_OPTIMAL` | `no` |
| `A03-3` | `rows=16, cols=16, max_tiles=32, mask_mode=explicit` | `256` | `168` | `81` | `PROVEN_OPTIMAL` | `no` |
| **Total** | | **`464`** | **`308`** | **`157`** | **`PROVEN_OPTIMAL`** | **`no`** |

## Formally Verified Lower-Bound Theorems

- `A03-1` (`>= 26`): `RaceToZero.Families.ExactTilingLowerBound.exactTiling_explicit_cost_ge_activeCells`
- `A03-2` (`>= 50`): `RaceToZero.Families.ExactTilingLowerBound.exactTiling_explicit_cost_ge_activeCells`
- `A03-3` (`>= 81`): `RaceToZero.Families.ExactTilingLowerBound.exactTiling_explicit_cost_ge_activeCells`

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/A03/v1/reference.sbean
python3 -m checkers.replay --input challenges/A03/v1/reference.sbean
```
