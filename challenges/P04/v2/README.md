# P04 v2 -- Multi-phase overlapped ReduceScatter and AllGather collective schedules (v2)

- **Status:** `review` / `draft` (staged v2 successor to archived PROVEN_OPTIMAL `P04 v1`)
- **Checker family:** `CommunicationSchedule` (`RaceToZero.Families.CommunicationSchedule.checkCommSchedule_sound`)
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Modelled collective communication cost (alpha * rounds + directed link bytes) (minimize)

## Scope

Harder v2 successor to archived PROVEN_OPTIMAL P04 v1 (v1 archived untouched; v1 was single-phase RS). Couples P gradient ReduceScatter chunks with P weight AllGather chunks simultaneously on 8-, 10-, and 12-rank heterogeneous multi-island chordal rings (ring + +/-2/+/-3 chords, port_limit=2); verified universally by checkCommSchedule_sound.

## Cases

| Case ID | Tier | Baseline | Reference |
|---|---|---|---|
| `P04-v2-1` | `Tier 3` | `252` | `210` |
| `P04-v2-2` | `Tier 4` | `378` | `315` |
| `P04-v2-3` | `Frontier` | `572` | `484` |

## Equivalence Audit

Distinct from P04 v1 (single-phase RS), P02 v2 (full AllReduce), and P03 v2 (asymmetric MoE): P04 v2 couples simultaneous RS + AG across 2P chunks on chordal multi-island rings.
