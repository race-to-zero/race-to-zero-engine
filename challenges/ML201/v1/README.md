# ML201 (v1): Dual-objective linear and quadratic buddy ring-attention CP partitioning

- **Checker family:** `BuddyRingAttentionBalance` (`RaceToZero.Families.BuddyRingAttentionBalance`)
- **Soundness theorem:** `RaceToZero.Families.BuddyRingAttentionBalance.checkBuddyRingBalance_sound`
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact scaled ring-attention communication proxy
- **Baseline total:** 2185216 | **Reference total:** 1857536
- **Provenance:** Clean-room Apache-2.0 (LiquidCP & Megatron Hybrid CP)

## Executable Scope
Exact buddy-aligned context-parallel partitioning across N=8, 16, 32 GPUs (16-32 variable-length sequences) with 10-12% dual linear+quadratic balance bounds.

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML201-1` | 75776 | 55296 |
| `ML201-2` | 380928 | 290816 |
| `ML201-3` | 1728512 | 1511424 |
