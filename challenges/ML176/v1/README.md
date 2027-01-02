# ML176 (v1): Heterogeneous stage-cost LLM pipeline scheduling

- **Checker family:** `PipelineMicrobatchSchedule` (`RaceToZero.Families.PipelineMicrobatchSchedule`)
- **Soundness theorem:** `RaceToZero.Families.PipelineMicrobatchSchedule.checkPipelineSchedule_sound`
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact pipeline makespan ticks
- **Baseline total:** 328 | **Reference total:** 200

## Executable Scope
Exact pipeline scheduling with heavy embedding/LM-head boundary stages and lighter middle transformer blocks (4/5/6 stages).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML176-1` | 82 | 52 |
| `ML176-2` | 120 | 78 |
| `ML176-3` | 126 | 70 |
