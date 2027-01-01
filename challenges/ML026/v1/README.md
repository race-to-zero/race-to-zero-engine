# ML026 (v1) — Variable-length and packed-document attention

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Lifecycle / Headroom status:** `optimal` / `PROVEN_OPTIMAL`
- **Executable scope:** Causal packed variable-length multi-document attention masks with irregular document boundaries, local windows, and per-document global anchor keys (16x16, 20x20, 24x24).
- **Headroom note:** All 3 cases formally proved optimal in pure core Lean 4.14.0 (upper = lower = 361). Shipped reference earns 0 pts; archived and excluded from bot search.
- **Verifier theorem:** `RaceToZero.Families.DynamicMaskCover.checkDynamicMaskCover_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Exact discrete attention-mask tile cover cost only; does not execute floating-point softmax or attention kernels.
- **Lower-bound replay:** `cd checkers/lean && lake build RaceToZero.LowerBoundCerts && python3 check_axioms.py` (shipped reference earns `0` pts; archived and excluded from bot search)

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Modeled tile area + build/metadata/partial-predicate overhead`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML026-1` | `max_tiles=256` | `204` | `114` | `92` | `PROVEN_OPTIMAL` | `no` |
| `ML026-2` | `max_tiles=400` | `244` | `145` | `112` | `PROVEN_OPTIMAL` | `no` |
| `ML026-3` | `max_tiles=512` | `352` | `187` | `157` | `PROVEN_OPTIMAL` | `no` |
| **Total** | | **`800`** | **`446`** | **`361`** | **`PROVEN_OPTIMAL`** | **`no`** |

## Formally Verified Lower-Bound Theorems

- `ML026-1` (`>= 92`): `RaceToZero.Families.DynamicMaskCoverOptimalCerts.opt_ml026_1`
- `ML026-2` (`>= 112`): `RaceToZero.Families.DynamicMaskCoverOptimalCerts.opt_ml026_2`
- `ML026-3` (`>= 157`): `RaceToZero.Families.DynamicMaskCoverOptimalCerts.opt_ml026_3`

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML026/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML026/v1/reference.sbean
```
