# ML065 (v1) — Adafactor factored second moments

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Lifecycle / Headroom status:** `optimal` / `PROVEN_OPTIMAL`
- **Executable scope:** Weighted-SRAM Adafactor update DAG with size-1 row/col factor accumulators vs size-3 parameter/gradient matrices across 2, 3, and 4 shards.
- **Headroom note:** All 3 cases formally proved optimal in pure core Lean 4.14.0 (upper = lower = 234). Shipped reference earns 0 pts; archived and excluded from bot search.
- **Verifier theorem:** `RaceToZero.Families.FusionRematDAG.checkFusionRematDAG_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Discrete optimizer state-traffic schedule abstraction only; does not verify floating-point Adafactor arithmetic.
- **Lower-bound replay:** `cd checkers/lean && lake build RaceToZero.LowerBoundCerts && python3 check_axioms.py` (shipped reference earns `0` pts; archived and excluded from bot search)

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Weighted HBM IO + rematerialization cost`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML065-1` | `num_nodes=18, capacity=13, allow_recompute=true` | `112` | `52` | `52` | `PROVEN_OPTIMAL` | `no` |
| `ML065-2` | `num_nodes=27, capacity=14, allow_recompute=true` | `168` | `78` | `78` | `PROVEN_OPTIMAL` | `no` |
| `ML065-3` | `num_nodes=36, capacity=15, allow_recompute=true` | `224` | `104` | `104` | `PROVEN_OPTIMAL` | `no` |
| **Total** | | **`504`** | **`234`** | **`234`** | **`PROVEN_OPTIMAL`** | **`no`** |

## Formally Verified Lower-Bound Theorems

- `ML065-1` (`>= 52`): `RaceToZero.Families.FusionRematLowerBound.checkMandatoryIOCert_sound`
- `ML065-2` (`>= 78`): `RaceToZero.Families.FusionRematLowerBound.checkMandatoryIOCert_sound`
- `ML065-3` (`>= 104`): `RaceToZero.Families.FusionRematLowerBound.checkMandatoryIOCert_sound`

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML065/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML065/v1/reference.sbean
```
