# ML051 (v1) — Residual plus RMSNorm forward and backward

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Lifecycle / Headroom status:** `optimal` / `PROVEN_OPTIMAL`
- **Executable scope:** Weighted-SRAM fused residual+RMSNorm forward+backward DAG across 3, 4, and 5 token tiles sharing gamma and accumulating dgamma.
- **Headroom note:** All 3 cases formally proved optimal in pure core Lean 4.14.0 (upper = lower = 252). Shipped reference earns 0 pts; archived and excluded from bot search.
- **Verifier theorem:** `RaceToZero.Families.FusionRematDAG.checkFusionRematDAG_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Discrete residual+RMSNorm fwd+bwd HBM-IO schedule abstraction only; does not verify floating-point reduction accuracy.
- **Lower-bound replay:** `cd checkers/lean && lake build RaceToZero.LowerBoundCerts && python3 check_axioms.py` (shipped reference earns `0` pts; archived and excluded from bot search)

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Weighted HBM IO + rematerialization cost`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML051-1` | `num_nodes=28, capacity=10, allow_recompute=true` | `154` | `64` | `64` | `PROVEN_OPTIMAL` | `no` |
| `ML051-2` | `num_nodes=37, capacity=11, allow_recompute=true` | `206` | `84` | `84` | `PROVEN_OPTIMAL` | `no` |
| `ML051-3` | `num_nodes=46, capacity=12, allow_recompute=true` | `258` | `104` | `104` | `PROVEN_OPTIMAL` | `no` |
| **Total** | | **`618`** | **`252`** | **`252`** | **`PROVEN_OPTIMAL`** | **`no`** |

## Formally Verified Lower-Bound Theorems

- `ML051-1` (`>= 64`): `RaceToZero.Families.FusionRematLowerBound.checkMandatoryIOCert_sound`
- `ML051-2` (`>= 84`): `RaceToZero.Families.FusionRematLowerBound.checkMandatoryIOCert_sound`
- `ML051-3` (`>= 104`): `RaceToZero.Families.FusionRematLowerBound.checkMandatoryIOCert_sound`

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML051/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML051/v1/reference.sbean
```
