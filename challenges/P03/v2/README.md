# P03 v2 -- Asymmetric MoE all-to-all dispatch and combine on heterogeneous links (v2)

- **Status:** `review` / `draft` (staged v2 successor to archived PROVEN_OPTIMAL `P03 v1`)
- **Checker family:** `CommunicationSchedule` (`RaceToZero.Families.CommunicationSchedule.checkCommSchedule_sound`)
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Modelled collective communication cost (alpha * rounds + directed link bytes) (minimize)

## Scope

Harder v2 successor to archived PROVEN_OPTIMAL P03 v1 (v1 archived untouched; v1 duplicated uniform AllGather). Combines asymmetric personalized multi-target dispatch (send) and sparse 3-source expert combine (reduce) over asymmetric directional link costs (1..4) on 2x4, 2x5, and 3x4 torus+express topologies; verified universally by checkCommSchedule_sound.

## Cases

| Case ID | Tier | Baseline | Reference |
|---|---|---|---|
| `P03-v2-1` | `Tier 3` | `217` | `119` |
| `P03-v2-2` | `Tier 4` | `296` | `137` |
| `P03-v2-3` | `Frontier` | `396` | `177` |

## Equivalence Audit

Strictly distinct from P03 v1 (uniform AllGather), P02 v2 (full AllReduce), and P04 v2 (RS+AG): P03 v2 models asymmetric personalized dispatch+partial-combine on heterogeneous directional tori.
