# ML105 v2 -- Large-grid multi-branch prefix-conditioned attention forest (v2)

- **Status:** `open` / `open` (live in `open_races.json`)
- **Checker family:** `DynamicMaskCover` (`RaceToZero.Families.DynamicMaskCover.checkDynamicMaskCover_sound`)
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Modeled tile area + build/metadata/partial-predicate overhead (minimize)

## Scope

Harder v2 successor to PROVEN_OPTIMAL ML105 v1 (v1 archived untouched; v1 used W=2 over 16/32/48). Scales causal multi-branch prefix-conditioned masks to 36x36 (5 branches, W=3, 10 prefix anchors), 44x44 (6 branches, W=4, 12 prefix anchors), and 52x52 (7 branches, W=4, 14 prefix anchors) over 9 tile shapes.

## Cases

| Case ID | Tier | Baseline | Reference |
|---|---|---|---|
| `ML105-v2-1` | `Tier 3` | `564` | `300` |
| `ML105-v2-2` | `Tier 4` | `728` | `350` |
| `ML105-v2-3` | `Frontier` | `868` | `403` |

## Equivalence Audit

Distinct from ML105 v1 (W=2, 2/4/6 branches) and ML026 v2 (single anchor per doc): ML105 v2 couples wider local windows with paired multi-token prefix anchors across 5-7 irregular branches.
