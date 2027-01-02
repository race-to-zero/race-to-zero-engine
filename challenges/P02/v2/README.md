# P02 v2 -- Hierarchical multi-island ring and tree AllReduce schedules (v2)

- **Status:** `review` / `draft` (staged v2 successor to archived PROVEN_OPTIMAL `P02 v1`)
- **Checker family:** `CommunicationSchedule` (`RaceToZero.Families.CommunicationSchedule.checkCommSchedule_sound`)
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Modelled collective communication cost (alpha * rounds + directed link bytes) (minimize)

## Scope

Harder v2 successor to archived PROVEN_OPTIMAL P02 v1 (v1 archived untouched; v1 was flat 6/8/10-rank AllGather). Full multi-chunk AllReduce (reduce + send) across 8, 12, and 16 ranks grouped into 4-rank NVLink islands (intra-island cost 1, inter-island rail cost 3, cross-rail bypass cost 4, port_limit=2); verified universally for exact algebraic sum conservation by checkCommSchedule_sound.

## Cases

| Case ID | Tier | Baseline | Reference |
|---|---|---|---|
| `P02-v2-1` | `Tier 3` | `266` | `132` |
| `P02-v2-2` | `Tier 4` | `506` | `216` |
| `P02-v2-3` | `Frontier` | `810` | `308` |

## Equivalence Audit

Distinct from P02 v1 (flat AllGather), P03 v2 (asymmetric MoE all-to-all), and P04 v2 (overlapped RS+AG): P02 v2 models hierarchical multi-island full AllReduce up to P=16.
