# P03 (v1) — Row-parallel reduce-scatter

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Lifecycle / Headroom status:** `optimal` / `PROVEN_OPTIMAL`
- **Executable scope:** Discrete collective communication scheduling abstraction for row-parallel ReduceScatter on bidirectional chordal rings (P = 6, 8, 10 ranks; port_limit = 2; cost = alpha*rounds + directed link bytes). Does not verify floating-point GEMM arithmetic.
- **Headroom note:** All 3 cases formally proved optimal in pure core Lean 4.14.0 (upper = lower = 248). Shipped reference earns 0 pts; archived and excluded from bot search.
- **Verifier theorem:** `RaceToZero.Families.CommunicationSchedule.checkCommSchedule_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Discrete collective communication schedule contract only; does not verify floating-point kernel arithmetic, autograd, or hardware NCCL lowering.
- **Lower-bound replay:** `cd checkers/lean && lake build RaceToZero.LowerBoundCerts && python3 check_axioms.py` (shipped reference earns `0` pts; archived and excluded from bot search)

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Modelled collective communication cost (alpha * rounds + directed link bytes)`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `P03-1` | `num_ranks=6, num_chunks=6, port_limit=2, max_rounds=14, max_transfers=62, alpha=6, num_edges=24` | `90` | `60` | `48` | `PROVEN_OPTIMAL` | `no` |
| `P03-2` | `num_ranks=8, num_chunks=8, port_limit=2, max_rounds=18, max_transfers=88, alpha=6, num_edges=32` | `140` | `98` | `80` | `PROVEN_OPTIMAL` | `no` |
| `P03-3` | `num_ranks=10, num_chunks=10, port_limit=2, max_rounds=22, max_transfers=122, alpha=6, num_edges=40` | `198` | `144` | `120` | `PROVEN_OPTIMAL` | `no` |
| **Total** | | **`428`** | **`302`** | **`248`** | **`PROVEN_OPTIMAL`** | **`no`** |

## Formally Verified Lower-Bound Theorems

- `P03-1` (`>= 48`): `RaceToZero.Families.CommPortLowerBound.commSchedule_cost_ge_portLowerBound`
- `P03-2` (`>= 80`): `RaceToZero.Families.CommPortLowerBound.commSchedule_cost_ge_portLowerBound`
- `P03-3` (`>= 120`): `RaceToZero.Families.CommPortLowerBound.commSchedule_cost_ge_portLowerBound`

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/P03/v1/reference.sbean
python3 -m checkers.replay --input challenges/P03/v1/reference.sbean
```
