# ML175 (v1): 6-stage memory-capped 1F1B-interleaved pipeline scheduling

- **Checker family:** `PipelineMicrobatchSchedule` (`RaceToZero.Families.PipelineMicrobatchSchedule`)
- **Soundness theorem:** `RaceToZero.Families.PipelineMicrobatchSchedule.checkPipelineSchedule_sound`
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact pipeline makespan ticks
- **Baseline total:** 312 | **Reference total:** 178

## Executable Scope
Exact 6-stage pipeline scheduling (4/6/8 microbatches) under tapered per-stage activation memory caps modeling 1F1B vs ZB-1P.

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML175-1` | 60 | 42 |
| `ML175-2` | 96 | 56 |
| `ML175-3` | 156 | 80 |
