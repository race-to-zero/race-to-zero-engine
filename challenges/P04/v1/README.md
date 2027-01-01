# P04 (v1) — Spatial halo exchange

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Lifecycle / Headroom status:** `optimal` / `PROVEN_OPTIMAL`
- **Executable scope:** Discrete collective communication scheduling abstraction for 2D-torus 8-neighbor (orthogonal + diagonal) spatial halo exchange (2x3, 2x4, 3x4 rank grids; port_limit = 2; cost = alpha*rounds + directed link bytes). Does not verify floating-point stencil arithmetic.
- **Headroom note:** All 3 cases formally proved optimal in pure core Lean 4.14.0 (upper = lower = 264). Shipped reference earns 0 pts; archived and excluded from bot search.
- **Verifier theorem:** `RaceToZero.Families.CommunicationSchedule.checkCommSchedule_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Discrete collective communication schedule contract only; does not verify floating-point kernel arithmetic, autograd, or hardware NCCL lowering.
- **Lower-bound replay:** `cd checkers/lean && lake build RaceToZero.LowerBoundCerts && python3 check_axioms.py` (shipped reference earns `0` pts; archived and excluded from bot search)

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Modelled collective communication cost (alpha * rounds + directed link bytes)`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `P04-1` | `num_ranks=6, num_chunks=6, port_limit=2, max_rounds=9, max_transfers=62, alpha=6, num_edges=18` | `78` | `72` | `54` | `PROVEN_OPTIMAL` | `no` |
| `P04-2` | `num_ranks=8, num_chunks=8, port_limit=2, max_rounds=9, max_transfers=72, alpha=6, num_edges=24` | `94` | `88` | `66` | `PROVEN_OPTIMAL` | `no` |
| `P04-3` | `num_ranks=12, num_chunks=12, port_limit=2, max_rounds=12, max_transfers=128, alpha=6, num_edges=48` | `216` | `210` | `144` | `PROVEN_OPTIMAL` | `no` |
| **Total** | | **`388`** | **`370`** | **`264`** | **`PROVEN_OPTIMAL`** | **`no`** |

## Formally Verified Lower-Bound Theorems

- `P04-1` (`>= 54`): `RaceToZero.Families.CommWeightedCutLowerBound.opt_p04_1`
- `P04-2` (`>= 66`): `RaceToZero.Families.CommWeightedCutLowerBound.opt_p04_2`
- `P04-3` (`>= 144`): `RaceToZero.Families.CommWeightedCutLowerBound.opt_p04_3`

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/P04/v1/reference.sbean
python3 -m checkers.replay --input challenges/P04/v1/reference.sbean
```
