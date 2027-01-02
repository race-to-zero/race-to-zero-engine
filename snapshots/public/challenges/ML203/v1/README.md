# ML203 (v1): Large-cluster mixed-alignment multi-scale buddy ring-attention partitioning (16-64 GPUs)

- **Checker family:** `BuddyRingAttentionBalance` (`RaceToZero.Families.BuddyRingAttentionBalance`)
- **Soundness theorem:** `RaceToZero.Families.BuddyRingAttentionBalance.checkBuddyRingBalance_sound`
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact scaled ring-attention communication proxy
- **Baseline total:** 14491648 | **Reference total:** 13490176
- **Provenance:** Clean-room Apache-2.0 (LiquidCP Large-Cluster & Sparse Ring Attention)

## Executable Scope
Exact large-cluster buddy CP partitioning across N=16, 32, 64 GPUs (28-48 mixed-alignment sequences) enforcing exact chunk divisibility and dual balance.

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML203-1` | 483328 | 403456 |
| `ML203-2` | 2326528 | 2060288 |
| `ML203-3` | 11681792 | 11026432 |
