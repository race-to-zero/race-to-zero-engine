# ML242 v1 -- Long-context GQA and Multi-Head Latent Attention 3-tier hierarchy scheduling

- **Status:** `review` / `draft` (staged Anti-Saturation Stream B open race (`ML242 v1`))
- **Checker family:** `CoupledHierarchySchedule` (`RaceToZero.Families.CoupledHierarchySchedule.checkHierSchedule_sound`)
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Weighted HBM + SRAM + recompute hierarchy cost (minimize)

## Scope

Large 18-, 22-, and 26-node CoupledHierarchySchedule DAGs (strictly larger than all prior 9..16-node races) modeling shared compressed KV-latent decompression, decoupled RoPE keys, and multi-group GQA attention under tight register (11..12) and SRAM (18..22) capacities; verified universally by checkHierSchedule_sound.

## Cases

| Case ID | Tier | Baseline | Reference |
|---|---|---|---|
| `ML242-1` | `Tier 3` | `1275` | `434` |
| `ML242-2` | `Tier 4` | `1710` | `492` |
| `ML242-3` | `Frontier` | `2185` | `594` |

## Equivalence Audit

Strictly larger (18/22/26 nodes) than all 12 existing CoupledHierarchySchedule races (max 16 nodes) and structurally models shared MLA KV-latent decompression across multiple query groups.
