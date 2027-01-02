# ML084 v2 -- Multi-source non-star MoE dispatch, expert compute, and combine overlap (v2)

- **Status:** `review` / `draft` (staged v2 successor to archived PROVEN_OPTIMAL `ML084 v1`)
- **Checker family:** `JointCommComputeSchedule` (`RaceToZero.Families.JointCommComputeSchedule.checkCommCompSchedule_sound`)
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Discrete-event schedule makespan (slots) (minimize)

## Scope

Harder v2 successor to archived PROVEN_OPTIMAL ML084 v1 (v1 archived untouched; v1 had compute_slots=1 and hit rank-compute LB). Multi-source non-star 2D torus+diagonal topology across 4, 6, and 8 ranks with port_limit=2, compute_slots=2, mixed 1-slot/2-slot expert tasks, and 2-hop dispatch/combine paths; reference makespan strictly exceeds compute-area and critical-path lower bounds. Verified universally by checkCommCompSchedule_sound.

## Cases

| Case ID | Tier | Baseline | Reference |
|---|---|---|---|
| `ML084-v2-1` | `Tier 3` | `165` | `29` |
| `ML084-v2-2` | `Tier 4` | `257` | `32` |
| `ML084-v2-3` | `Frontier` | `343` | `31` |

## Equivalence Audit

Strictly distinct from ML084 v1 (compute_slots=1 single-hop ring) and ML087/ML097 v2: ML084 v2 models multi-source 2D-torus MoE dispatch/combine with mixed 1/2-slot compute packing.
