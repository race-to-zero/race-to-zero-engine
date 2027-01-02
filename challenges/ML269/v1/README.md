# ML269 (v1): Interleaved DualPipe / Zero-Bubble V-schedule with heterogeneous F/B/W stage latencies & tight memory caps

- **Checker family:** `PipelineMicrobatchSchedule` (`RaceToZero.Families.PipelineMicrobatchSchedule`)
- **Soundness theorem:** `RaceToZero.Families.PipelineMicrobatchSchedule.checkPipelineSchedule_sound`
- **Safe Bean block:** `pipeline_schedule`
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact pipeline makespan ticks
- **Baseline total:** 1343 | **Reference total:** 586
- **Provenance:** Clean-room Apache-2.0 - Heterogeneous DualPipe / Zero-Bubble V-Schedule 3D-Parallel Traces (clean-room frontier extension)

## Executable Scope
Exact 8-to-10-stage, 10-to-12-microbatch F/B/W pipeline scheduling with heterogeneous boundary/MoE latencies and tight tapered per-stage activation caps.

## Cases
| Case | Tier | Baseline | Reference |
|---|---|---:|---:|
| `ML269-1` | Tier 4 | 335 | 153 |
| `ML269-2` | Tier 4 | 504 | 228 |
| `ML269-3` | Tier 5 | 504 | 205 |
