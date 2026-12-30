# V08 (v1) — Expert output recombination

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Lifecycle / Headroom status:** `optimal` / `PROVEN_OPTIMAL`
- **Executable scope:** Discrete grouped tile-height packing schedule for expert output recombination (4, 6, 8 groups; allowed_heights = [2, 4, 8, 16, 32]); does not verify FP32 GEMM.
- **Headroom note:** All 3 cases formally proved optimal in pure core Lean 4.14.0 (upper = lower = 258). Shipped reference earns 0 pts; archived and excluded from bot search.
- **Verifier theorem:** `RaceToZero.Families.ExactTilingSchedule.checkGroupedPacking_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Exact discrete work-slot/tile-schedule contract only; does not prove floating-point kernel numerical equivalence.
- **Lower-bound replay:** `cd checkers/lean && lake build RaceToZero.LowerBoundCerts && python3 check_axioms.py` (shipped reference earns `0` pts; archived and excluded from bot search)

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Modelled slow-memory block transfers under fixed cache and recomputation limits`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `V08-1` | `num_groups=4, total_items=68, allowed_heights=2,4,8,16,32` | `128` | `88` | `72` | `PROVEN_OPTIMAL` | `no` |
| `V08-2` | `num_groups=6, total_items=85, allowed_heights=2,4,8,16,32` | `160` | `96` | `90` | `PROVEN_OPTIMAL` | `no` |
| `V08-3` | `num_groups=8, total_items=90, allowed_heights=2,4,8,16,32` | `224` | `128` | `96` | `PROVEN_OPTIMAL` | `no` |
| **Total** | | **`512`** | **`312`** | **`258`** | **`PROVEN_OPTIMAL`** | **`no`** |

## Formally Verified Lower-Bound Theorems

- `V08-1` (`>= 72`): `RaceToZero.Families.ExactTilingLowerBound.bucketPacking_cost_ge_minHeightAligned`
- `V08-2` (`>= 90`): `RaceToZero.Families.ExactTilingLowerBound.bucketPacking_cost_ge_minHeightAligned`
- `V08-3` (`>= 96`): `RaceToZero.Families.ExactTilingLowerBound.bucketPacking_cost_ge_minHeightAligned`

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/V08/v1/reference.sbean
python3 -m checkers.replay --input challenges/V08/v1/reference.sbean
```
