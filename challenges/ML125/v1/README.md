# ML125 (v1) -- Heterogeneous hybrid ZeRO-2/3 gradient AllReduce + ReduceScatter with pre-reduced shards

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Status:** `review` / `draft` (staged for maintainer review; NOT yet in `open_races.json`)
- **Requires backward:** `false`
- **Executable scope:** Discrete BSP hybrid ZeRO-2/3 gradient-collective scheduling abstraction across 4, 6, and 8 ranks (1 full AllReduce chunk + 4/5/6 ZeRO ReduceScatter chunks; multi-bit disjoint pre-reduced initial masks; asymmetric directed link costs in {1,2,3,4,6,7}; port_limit 1..2). Verified positive gap ref > max(cut_LB, port_LB, hop_LB) on all 3 cases. Strictly distinct from ML048/ML067/ML079/ML080/P01/P02/P03/Q08 (all of which use pure one-hot init_masks=2^r and uniform single-collective targets). Scheduling abstraction only; requires_backward=false -- does not verify floating-point reductions or hardware NCCL timing.
- **Verifier theorem:** `RaceToZero.Families.CommunicationSchedule.checkCommSchedule_sound` (pure core Lean 4.14.0, standard axioms only)
- **Equivalence audit:** Audited against all 14 open CommunicationSchedule races: zero open races combine multi-bit pre-reduced initial masks, mixed AllReduce+ReduceScatter chunk targets, and asymmetric directed costs u->v != v->u.
- **Scope disclaimer:** Discrete BSP collective schedule abstraction only; does not verify floating-point reductions, ZeRO optimizer math, or hardware NCCL timing.

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Modeled alpha-beta collective cost (alpha*rounds + directed link bytes)`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status |
|---|---|---:|---:|---:|---|
| `ML125-1` | `num_ranks=4, num_chunks=5, port_limit=1, max_rounds=64, max_transfers=96, alpha=8, num_edges=12` | `192` | `112` | `Unproved` | `HEADROOM_UNKNOWN` |
| `ML125-2` | `num_ranks=6, num_chunks=6, port_limit=2, max_rounds=64, max_transfers=108, alpha=10, num_edges=26` | `316` | `139` | `Unproved` | `HEADROOM_UNKNOWN` |
| `ML125-3` | `num_ranks=8, num_chunks=7, port_limit=2, max_rounds=64, max_transfers=168, alpha=10, num_edges=44` | `497` | `230` | `Unproved` | `HEADROOM_UNKNOWN` |
| **Total** | | **`1005`** | **`481`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML125/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML125/v1/reference.sbean
```
