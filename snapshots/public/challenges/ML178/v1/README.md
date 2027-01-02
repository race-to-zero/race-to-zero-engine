# ML178 (v1): Activation-constrained checkpoint-split pipeline scheduling

- **Checker family:** `PipelineMicrobatchSchedule` (`RaceToZero.Families.PipelineMicrobatchSchedule`)
- **Soundness theorem:** `RaceToZero.Families.PipelineMicrobatchSchedule.checkPipelineSchedule_sound`
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact pipeline makespan ticks
- **Baseline total:** 438 | **Reference total:** 288

## Executable Scope
Exact activation-checkpointed pipeline scheduling where B = 2*F (recompute cost) under tight activation caps (4/5/6 stages).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML178-1` | 102 | 74 |
| `ML178-2` | 152 | 104 |
| `ML178-3` | 184 | 110 |
