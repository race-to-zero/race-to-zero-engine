# V07 (v1) — Capacity-limited expert routing

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Lifecycle / Headroom status:** `optimal` / `PROVEN_OPTIMAL`
- **Executable scope:** Discrete grouped tile-height packing schedule across 4, 6, and 8 expert groups (allowed_heights = [2, 4, 8, 16, 32]), minimizing padded tile-row slots; does not verify floating-point MoE routing or GEMM kernel equivalence.
- **Headroom note:** All 3 cases formally proved optimal in pure core Lean 4.14.0 (upper = lower = 228). Shipped reference earns 0 pts; archived and excluded from bot search.
- **Verifier theorem:** `RaceToZero.Families.ExactTilingSchedule.checkGroupedPacking_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Exact discrete work-slot/tile-schedule contract only; does not prove floating-point kernel numerical equivalence.
- **Lower-bound replay:** `cd checkers/lean && lake build RaceToZero.LowerBoundCerts && python3 check_axioms.py` (shipped reference earns `0` pts; archived and excluded from bot search)

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Temporary bytes read and written under fixed local storage and recomputation limits`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `V07-1` | `num_groups=4, total_items=84, allowed_heights=2,4,8,16,32` | `128` | `96` | `84` | `PROVEN_OPTIMAL` | `no` |
| `V07-2` | `num_groups=6, total_items=85, allowed_heights=2,4,8,16,32` | `160` | `104` | `86` | `PROVEN_OPTIMAL` | `no` |
| `V07-3` | `num_groups=8, total_items=56, allowed_heights=2,4,8,16,32` | `224` | `80` | `58` | `PROVEN_OPTIMAL` | `no` |
| **Total** | | **`512`** | **`280`** | **`228`** | **`PROVEN_OPTIMAL`** | **`no`** |

## Formally Verified Lower-Bound Theorems

- `V07-1` (`>= 84`): `RaceToZero.Families.ExactTilingLowerBound.bucketPacking_cost_ge_minHeightAligned`
- `V07-2` (`>= 86`): `RaceToZero.Families.ExactTilingLowerBound.bucketPacking_cost_ge_minHeightAligned`
- `V07-3` (`>= 58`): `RaceToZero.Families.ExactTilingLowerBound.bucketPacking_cost_ge_minHeightAligned`

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/V07/v1/reference.sbean
python3 -m checkers.replay --input challenges/V07/v1/reference.sbean
```
