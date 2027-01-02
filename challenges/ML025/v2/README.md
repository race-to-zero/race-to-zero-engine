# ML025 v2 -- Large-grid block-sparse local and global attention masks (v2)

- **Status:** `open` / `open` (live in `open_races.json`)
- **Checker family:** `DynamicMaskCover` (`RaceToZero.Families.DynamicMaskCover.checkDynamicMaskCover_sound`)
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Modeled tile area + build/metadata/partial-predicate overhead (minimize)

## Scope

Harder v2 successor to PROVEN_OPTIMAL ML025 v1 (v1 archived untouched; v1 capped at 24x24 with 5 tile shapes). Scales non-causal local+global masks to 32x32 (W=5, 4 sinks), 40x40 (W=6, 5 sinks), and 48x48 (W=6, 6 sinks) over 9 allowed tile shapes incl. 1x2, 2x1, 4x8, 8x4 and partial-predicate tiles; verified pointwise in DynamicMaskCover.lean.

## Cases

| Case ID | Tier | Baseline | Reference |
|---|---|---|---|
| `ML025-v2-1` | `Tier 3` | `796` | `598` |
| `ML025-v2-2` | `Tier 4` | `1263` | `933` |
| `ML025-v2-3` | `Frontier` | `1547` | `1139` |

## Equivalence Audit

Distinct from ML025 v1 (16/20/24, 5 shapes) and causal ML026/ML105: ML025 v2 models large single-document bidirectional local-band + multi-stride global-sink masks.
