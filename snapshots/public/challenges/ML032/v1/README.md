# ML032 (v1) — Distributed context-parallel attention

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Lifecycle / Headroom status:** `optimal` / `PROVEN_OPTIMAL`
- **Executable scope:** Exact BSP Ring-Attention KV-chunk AllGather schedule across 4, 6, and 8 ranks (chunks=4/6/8, latency alpha=8/10/12).
- **Headroom note:** All 3 cases formally proved optimal in pure core Lean 4.14.0 (upper = lower = 354). Shipped reference earns 0 pts; archived and excluded from bot search.
- **Verifier theorem:** `RaceToZero.Families.CommunicationSchedule.checkCommSchedule_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Discrete BSP collective schedule abstraction only; does not verify floating-point reductions or hardware NCCL timing.
- **Lower-bound replay:** `cd checkers/lean && lake build RaceToZero.LowerBoundCerts && python3 check_axioms.py` (shipped reference earns `0` pts; archived and excluded from bot search)

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Modeled alpha-beta latency + bandwidth transfer cost`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML032-1` | `num_ranks=4, num_chunks=4, port_limit=1, max_rounds=20, max_transfers=28, alpha=8, num_edges=8` | `120` | `48` | `48` | `PROVEN_OPTIMAL` | `no` |
| `ML032-2` | `num_ranks=6, num_chunks=6, port_limit=1, max_rounds=38, max_transfers=46, alpha=10, num_edges=12` | `360` | `110` | `110` | `PROVEN_OPTIMAL` | `no` |
| `ML032-3` | `num_ranks=8, num_chunks=8, port_limit=1, max_rounds=64, max_transfers=72, alpha=12, num_edges=16` | `784` | `196` | `196` | `PROVEN_OPTIMAL` | `no` |
| **Total** | | **`1264`** | **`354`** | **`354`** | **`PROVEN_OPTIMAL`** | **`no`** |

## Formally Verified Lower-Bound Theorems

- `ML032-1` (`>= 48`): `RaceToZero.Families.CommPortLowerBound.commSchedule_cost_ge_portLowerBound`
- `ML032-2` (`>= 110`): `RaceToZero.Families.CommPortLowerBound.commSchedule_cost_ge_portLowerBound`
- `ML032-3` (`>= 196`): `RaceToZero.Families.CommPortLowerBound.commSchedule_cost_ge_portLowerBound`

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML032/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML032/v1/reference.sbean
```
