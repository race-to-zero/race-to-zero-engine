# ML026 v2 -- Large-grid variable-length packed-document causal attention (v2)

- **Status:** `open` / `open` (live in `open_races.json`)
- **Checker family:** `DynamicMaskCover` (`RaceToZero.Families.DynamicMaskCover.checkDynamicMaskCover_sound`)
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Modeled tile area + build/metadata/partial-predicate overhead (minimize)

## Scope

Harder v2 successor to PROVEN_OPTIMAL ML026 v1 (v1 archived untouched; v1 capped at 24x24 with 5 tile shapes). Scales causal irregular packed-document masks to 32x32 (docs [7,9,6,10], W=5), 40x40 (docs [8,6,9,7,10], W=6), and 48x48 (docs [7,9,8,6,10,8], W=6) with per-document anchors and 9 tile shapes; verified pointwise in DynamicMaskCover.lean.

## Cases

| Case ID | Tier | Baseline | Reference |
|---|---|---|---|
| `ML026-v2-1` | `Tier 3` | `560` | `269` |
| `ML026-v2-2` | `Tier 4` | `724` | `343` |
| `ML026-v2-3` | `Frontier` | `868` | `412` |

## Equivalence Audit

Distinct from ML026 v1 (16/20/24) and ML025 v2 (non-causal single-doc): ML026 v2 enforces strict causal + multi-document isolation across 4-6 asymmetric document lengths.
