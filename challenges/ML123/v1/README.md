# ML123 (v1) -- Multi-layer KV-cache compaction and attention-sink eviction schedule

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Status:** `review` / `draft` (staged for maintainer review; NOT yet in `open_races.json`)
- **Requires backward:** `false`
- **Executable scope:** Unit-slot fast-memory DAG scheduling abstraction for 2-, 3-, and 4-layer attention-sink + sliding-window KV compaction graphs (17, 24, and 35 nodes; 2 pinned sinks + rolling compacted state + W=3..4 window; tight capacity=4; allow_recompute=true; load=6, store=5, recompute=2). Both final compacted KV state and final layer output must be stored. Distinct from A05 (8..14-node no-recompute paged decode), T05 (copy-on-write prefix branch, no-recompute), and staged ML113 (radix-tree shared prefix). Scheduling abstraction only; requires_backward=false -- does not verify floating-point attention arithmetic or backward gradients.
- **Verifier theorem:** `RaceToZero.Families.MemorySchedule.checkMemSchedule_sound` (pure core Lean 4.14.0, standard axioms only)
- **Equivalence audit:** Audited against A05, T05, and staged ML113: zero radix-tree branching, zero copy-on-write prefix fan-out; models persistent sinks + mid-context compaction + rolling sliding window with allow_recompute=true.
- **Scope disclaimer:** Discrete unit-slot fast-memory scheduling abstraction only; does not verify floating-point attention arithmetic, dynamic allocator fragmentation, or hardware HBM latency.

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Modelled HBM transfer + compaction recompute cost`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status |
|---|---|---:|---:|---:|---|
| `ML123-1` | `num_nodes=17, capacity=4, load_cost=6, store_cost=5, recompute_cost=2, allow_recompute=true` | `210` | `98` | `Unproved` | `HEADROOM_UNKNOWN` |
| `ML123-2` | `num_nodes=24, capacity=4, load_cost=6, store_cost=5, recompute_cost=2, allow_recompute=true` | `318` | `139` | `Unproved` | `HEADROOM_UNKNOWN` |
| `ML123-3` | `num_nodes=35, capacity=4, load_cost=6, store_cost=5, recompute_cost=2, allow_recompute=true` | `494` | `204` | `Unproved` | `HEADROOM_UNKNOWN` |
| **Total** | | **`1022`** | **`441`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML123/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML123/v1/reference.sbean
```
