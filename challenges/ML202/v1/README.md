# ML202 (v1): Tight-tolerance heavy-tail long-context buddy CP balancing (GitHub repo skew)

- **Checker family:** `BuddyRingAttentionBalance` (`RaceToZero.Families.BuddyRingAttentionBalance`)
- **Soundness theorem:** `RaceToZero.Families.BuddyRingAttentionBalance.checkBuddyRingBalance_sound`
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact scaled ring-attention communication proxy
- **Baseline total:** 3227648 | **Reference total:** 3043328
- **Provenance:** Clean-room Apache-2.0 (LiquidCP GitHub Skew & Ring FlashAttention)

## Executable Scope
Exact tight-tolerance (5-6%) buddy CP partitioning across N=8, 16, 32 GPUs (18-36 skewed sequences up to 16K tokens, chunk_align=256).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML202-1` | 122880 | 106496 |
| `ML202-2` | 565248 | 495616 |
| `ML202-3` | 2539520 | 2441216 |
