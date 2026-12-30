# ML066 (v1) — Lion and momentum update fusion

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Lifecycle / Headroom status:** `optimal` / `PROVEN_OPTIMAL`
- **Executable scope:** Weighted-SRAM Lion sign-momentum dual-beta update DAG fusing moment/sign/parameter steps across 3, 4, and 5 parameter shards.
- **Headroom note:** All 3 cases formally proved optimal in pure core Lean 4.14.0 (upper = lower = 360). Shipped reference earns 0 pts; archived and excluded from bot search.
- **Verifier theorem:** `RaceToZero.Families.FusionRematDAG.checkFusionRematDAG_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Discrete optimizer state-traffic schedule abstraction only; does not verify floating-point sign-momentum arithmetic.
- **Lower-bound replay:** `cd checkers/lean && lake build RaceToZero.LowerBoundCerts && python3 check_axioms.py` (shipped reference earns `0` pts; archived and excluded from bot search)

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Weighted HBM IO + rematerialization cost`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML066-1` | `num_nodes=21, capacity=13, allow_recompute=true` | `186` | `90` | `90` | `PROVEN_OPTIMAL` | `no` |
| `ML066-2` | `num_nodes=28, capacity=14, allow_recompute=true` | `248` | `120` | `120` | `PROVEN_OPTIMAL` | `no` |
| `ML066-3` | `num_nodes=35, capacity=15, allow_recompute=true` | `310` | `150` | `150` | `PROVEN_OPTIMAL` | `no` |
| **Total** | | **`744`** | **`360`** | **`360`** | **`PROVEN_OPTIMAL`** | **`no`** |

## Formally Verified Lower-Bound Theorems

- `ML066-1` (`>= 90`): `RaceToZero.Families.FusionRematLowerBound.checkMandatoryIOCert_sound`
- `ML066-2` (`>= 120`): `RaceToZero.Families.FusionRematLowerBound.checkMandatoryIOCert_sound`
- `ML066-3` (`>= 150`): `RaceToZero.Families.FusionRematLowerBound.checkMandatoryIOCert_sound`

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML066/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML066/v1/reference.sbean
```
