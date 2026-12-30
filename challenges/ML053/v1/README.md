# ML053 (v1) — Attention plus output projection fusion

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Lifecycle / Headroom status:** `optimal` / `PROVEN_OPTIMAL`
- **Executable scope:** Weighted-SRAM fused attention + W_o output projection fwd+bwd DAG across 3, 4, and 5 tiles eliminating intermediate O HBM materialization.
- **Headroom note:** All 3 cases formally proved optimal in pure core Lean 4.14.0 (upper = lower = 312). Shipped reference earns 0 pts; archived and excluded from bot search.
- **Verifier theorem:** `RaceToZero.Families.FusionRematDAG.checkFusionRematDAG_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Discrete attention+O-proj HBM-IO schedule abstraction only; does not verify floating-point GEMM or softmax arithmetic.
- **Lower-bound replay:** `cd checkers/lean && lake build RaceToZero.LowerBoundCerts && python3 check_axioms.py` (shipped reference earns `0` pts; archived and excluded from bot search)

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Weighted HBM IO + rematerialization cost`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML053-1` | `num_nodes=28, capacity=13, allow_recompute=true` | `200` | `80` | `80` | `PROVEN_OPTIMAL` | `no` |
| `ML053-2` | `num_nodes=37, capacity=14, allow_recompute=true` | `268` | `104` | `104` | `PROVEN_OPTIMAL` | `no` |
| `ML053-3` | `num_nodes=46, capacity=15, allow_recompute=true` | `336` | `128` | `128` | `PROVEN_OPTIMAL` | `no` |
| **Total** | | **`804`** | **`312`** | **`312`** | **`PROVEN_OPTIMAL`** | **`no`** |

## Formally Verified Lower-Bound Theorems

- `ML053-1` (`>= 80`): `RaceToZero.Families.FusionRematLowerBound.checkMandatoryIOCert_sound`
- `ML053-2` (`>= 104`): `RaceToZero.Families.FusionRematLowerBound.checkMandatoryIOCert_sound`
- `ML053-3` (`>= 128`): `RaceToZero.Families.FusionRematLowerBound.checkMandatoryIOCert_sound`

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML053/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML053/v1/reference.sbean
```
