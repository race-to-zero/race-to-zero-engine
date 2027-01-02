# ML270 (v1): Large-context GQA/MLA paged KV + activation checkpoint memory schedule (44/54/64 nodes)

- **Checker family:** `MemorySchedule` (`RaceToZero.Families.MemorySchedule`)
- **Soundness theorem:** `RaceToZero.Families.MemorySchedule.checkMemSchedule_sound`
- **Safe Bean block:** `memsched`
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Fast-memory transfer and recomputation cost
- **Baseline total:** 1177 | **Reference total:** 652
- **Provenance:** Clean-room Apache-2.0 - Long-Context GQA/MLA Paged-KV & Activation Checkpointing DAGs (clean-room frontier extension)

## Executable Scope
Exact SRAM/HBM pebbling and selective rematerialization over 4/5/6-layer GQA/MLA paged-KV and residual activation-checkpoint DAGs (44/54/64 nodes, capacity 6/6/7).

## Cases
| Case | Tier | Baseline | Reference |
|---|---|---:|---:|
| `ML270-1` | Tier 4 | 302 | 163 |
| `ML270-2` | Tier 4 | 420 | 238 |
| `ML270-3` | Tier 5 | 455 | 251 |
