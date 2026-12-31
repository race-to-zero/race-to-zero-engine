# ML124 (v1) -- Contention-limited MoE expert token-dispatch over 2-tier relay-switch fat-tree

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Status:** `review` / `draft` (staged for maintainer review; NOT yet in `open_races.json`)
- **Requires backward:** `false`
- **Executable scope:** Discrete BSP MoE token-dispatch scheduling abstraction on 2-tier relay-switch fat-trees (4+2=6, 6+2=8, and 8+2=10 ranks; dedicated transit switches with zero initial/target chunks; NO direct cross-pod edges; asymmetric uplink/downlink costs 2/3 or 2/4; port_limit 1..2; 8/12/16 skewed chunks). Verified positive gap ref > max(cut_LB, port_LB, hop_LB) on all 3 cases. Strictly distinct from ML082 (flat complete graph with symmetric 1/3 costs and zero switches). Scheduling abstraction only; requires_backward=false -- does not verify floating-point token tensors, dynamic router gates, or hardware NCCL/NVLink timing.
- **Verifier theorem:** `RaceToZero.Families.CommunicationSchedule.checkCommSchedule_sound` (pure core Lean 4.14.0, standard axioms only)
- **Equivalence audit:** Audited against ML082 and all 13 other open CommunicationSchedule races: zero other MoE races use transit spine switches with zero init/target masks and asymmetric uplink/downlink costs with no cross-pod shortcuts.
- **Scope disclaimer:** Discrete BSP collective schedule abstraction only; does not verify floating-point reductions, dynamic MoE token gating, or hardware NCCL/IB timing.

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Modeled alpha-beta collective cost (alpha*rounds + directed link bytes)`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status |
|---|---|---:|---:|---:|---|
| `ML124-1` | `num_ranks=6, num_chunks=8, port_limit=1, max_rounds=24, max_transfers=48, alpha=10, num_edges=20` | `186` | `116` | `Unproved` | `HEADROOM_UNKNOWN` |
| `ML124-2` | `num_ranks=8, num_chunks=12, port_limit=2, max_rounds=36, max_transfers=48, alpha=10, num_edges=36` | `267` | `117` | `Unproved` | `HEADROOM_UNKNOWN` |
| `ML124-3` | `num_ranks=10, num_chunks=16, port_limit=2, max_rounds=48, max_transfers=64, alpha=12, num_edges=56` | `446` | `182` | `Unproved` | `HEADROOM_UNKNOWN` |
| **Total** | | **`899`** | **`415`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML124/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML124/v1/reference.sbean
```
