# ML081 (v1) — Expert dispatch and combine

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Lifecycle / Headroom status:** `optimal` / `PROVEN_OPTIMAL`
- **Executable scope:** Grouped MoE expert token tile-packing schedule across 6, 10, and 12 skewed experts with allowed tile heights [4, 8, 16, 32, 64] minimizing padded rows.
- **Headroom note:** All 3 cases formally proved optimal in pure core Lean 4.14.0 (upper = lower = 632). Shipped reference earns 0 pts; archived and excluded from bot search.
- **Verifier theorem:** `RaceToZero.Families.ExactTilingSchedule.checkGroupedPacking_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Discrete padded-row packing plan only (tile_plan_only); excludes GEMM arithmetic, floating-point rounding, and GPU all-to-all dispatch latency.
- **Lower-bound replay:** `cd checkers/lean && lake build RaceToZero.LowerBoundCerts && python3 check_axioms.py` (shipped reference earns `0` pts; archived and excluded from bot search)

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Total padded expert rows`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML081-1` | `num_groups=6, total_items=115, allowed_heights=4,8,16,32,64` | `224` | `120` | `120` | `PROVEN_OPTIMAL` | `no` |
| `ML081-2` | `num_groups=10, total_items=206, allowed_heights=4,8,16,32,64` | `352` | `220` | `220` | `PROVEN_OPTIMAL` | `no` |
| `ML081-3` | `num_groups=12, total_items=273, allowed_heights=4,8,16,32,64` | `448` | `292` | `292` | `PROVEN_OPTIMAL` | `no` |
| **Total** | | **`1024`** | **`632`** | **`632`** | **`PROVEN_OPTIMAL`** | **`no`** |

## Formally Verified Lower-Bound Theorems

- `ML081-1` (`>= 120`): `RaceToZero.Families.ExactTilingLowerBound.bucketPacking_cost_ge_minHeightAligned`
- `ML081-2` (`>= 220`): `RaceToZero.Families.ExactTilingLowerBound.bucketPacking_cost_ge_minHeightAligned`
- `ML081-3` (`>= 292`): `RaceToZero.Families.ExactTilingLowerBound.bucketPacking_cost_ge_minHeightAligned`

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML081/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML081/v1/reference.sbean
```
