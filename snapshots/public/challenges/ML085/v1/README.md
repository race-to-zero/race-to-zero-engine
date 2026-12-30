# ML085 (v1) — Tensor-parallel transformer execution

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Lifecycle / Headroom status:** `optimal` / `PROVEN_OPTIMAL`
- **Executable scope:** Exact BSP dual-phase tensor-parallel ring AllGather (column+row TP shards, 2x chunk count) across 4, 6, and 8 ranks with port_limit=2.
- **Headroom note:** All 3 cases formally proved optimal in pure core Lean 4.14.0 (upper = lower = 369). Shipped reference earns 0 pts; archived and excluded from bot search.
- **Verifier theorem:** `RaceToZero.Families.CommunicationSchedule.checkCommSchedule_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Discrete BSP collective schedule abstraction only; does not verify floating-point reductions or hardware NCCL timing.
- **Lower-bound replay:** `cd checkers/lean && lake build RaceToZero.LowerBoundCerts && python3 check_axioms.py` (shipped reference earns `0` pts; archived and excluded from bot search)

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Modeled alpha-beta latency + bandwidth transfer cost`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML085-1` | `num_ranks=4, num_chunks=8, port_limit=2, max_rounds=32, max_transfers=40, alpha=9, num_edges=8` | `240` | `51` | `51` | `PROVEN_OPTIMAL` | `no` |
| `ML085-2` | `num_ranks=6, num_chunks=12, port_limit=2, max_rounds=28, max_transfers=76, alpha=11, num_edges=12` | `280` | `115` | `115` | `PROVEN_OPTIMAL` | `no` |
| `ML085-3` | `num_ranks=8, num_chunks=16, port_limit=2, max_rounds=36, max_transfers=128, alpha=13, num_edges=16` | `476` | `203` | `203` | `PROVEN_OPTIMAL` | `no` |
| **Total** | | **`996`** | **`369`** | **`369`** | **`PROVEN_OPTIMAL`** | **`no`** |

## Formally Verified Lower-Bound Theorems

- `ML085-1` (`>= 51`): `RaceToZero.Families.CommPortLowerBound.commSchedule_cost_ge_portLowerBound`
- `ML085-2` (`>= 115`): `RaceToZero.Families.CommPortLowerBound.commSchedule_cost_ge_portLowerBound`
- `ML085-3` (`>= 203`): `RaceToZero.Families.CommPortLowerBound.commSchedule_cost_ge_portLowerBound`

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML085/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML085/v1/reference.sbean
```
