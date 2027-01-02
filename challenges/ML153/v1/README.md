# ML153 (v1): Multi-turn prompt-branching recurrent state reuse

- **Checker family:** `BranchingStateRecovery` (`RaceToZero.Families.BranchingStateRecovery`)
- **Soundness theorem:** `RaceToZero.Families.BranchingStateRecovery.checkBranchingState_sound`
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact recovery trace actions (apply/rollback/checkpoint/evict/restore)
- **Baseline total:** 76 | **Reference total:** 46

## Executable Scope
Exact branching recurrent-state recovery with long shared multi-turn prompt prefixes and diverging completions (10/12/14 nodes).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML153-1` | 20 | 12 |
| `ML153-2` | 24 | 15 |
| `ML153-3` | 32 | 19 |
