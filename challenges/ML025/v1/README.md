# ML025 (v1) — Block-sparse attention with arbitrary fixed masks

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Lifecycle / Headroom status:** `optimal` / `PROVEN_OPTIMAL`
- **Executable scope:** Non-causal block-sparse attention masks combining local sliding windows and fixed global sink keys (16x16, 20x20, 24x24). Exact full+partial tile cover verified pointwise in Lean 4.14.0.
- **Headroom note:** All 3 cases formally proved optimal in pure core Lean 4.14.0 (upper = lower = 880). Shipped reference earns 0 pts; archived and excluded from bot search.
- **Verifier theorem:** `RaceToZero.Families.DynamicMaskCover.checkDynamicMaskCover_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Exact discrete attention-mask tile cover cost only; does not execute floating-point softmax or attention kernels.
- **Lower-bound replay:** `cd checkers/lean && lake build RaceToZero.LowerBoundCerts && python3 check_axioms.py` (shipped reference earns `0` pts; archived and excluded from bot search)

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Modeled tile area + build/metadata/partial-predicate overhead`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML025-1` | `max_tiles=256` | `492` | `195` | `191` | `PROVEN_OPTIMAL` | `no` |
| `ML025-2` | `max_tiles=400` | `800` | `356` | `305` | `PROVEN_OPTIMAL` | `no` |
| `ML025-3` | `max_tiles=512` | `992` | `443` | `384` | `PROVEN_OPTIMAL` | `no` |
| **Total** | | **`2284`** | **`994`** | **`880`** | **`PROVEN_OPTIMAL`** | **`no`** |

## Formally Verified Lower-Bound Theorems

- `ML025-1` (`>= 191`): `RaceToZero.Families.DynamicMaskCoverOptimalCerts.opt_ml025_1`
- `ML025-2` (`>= 305`): `RaceToZero.Families.DynamicMaskCoverOptimalCerts.opt_ml025_2`
- `ML025-3` (`>= 384`): `RaceToZero.Families.DynamicMaskCoverOptimalCerts.opt_ml025_3`

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML025/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML025/v1/reference.sbean
```
