# N03 (v2) — Competitive Sparse Matrix-Vector Row Reordering

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 competitive specification replacing the solved 8-row tutorial (`N03 v1` / `demo-spmv`, kept untouched for regression). Public submissions use **native Safe Bean v2 (`#@kind alg`)** (`perm` + `schedule` with `restore identity;`).

## Frozen Cases & Verified Results

| Case | Matrix Shape | Block Grid | LRU Cap | Reordering Params | Identity Baseline | SA-Discovered Verified | Net Savings |
|---|---|---|---:|---|---:|---:|---:|
| `N03-1` | `64×64` | `16×16` (`4×4` blocks) | `5` | `perm=1, restore/blk=4` | `72` (`72 + 0`) | `28` (`23 + 5`) | `-61.1%` |
| `N03-2` | `256×256` | `32×32` (`8×8` blocks) | `6` | `perm=2, restore/blk=4` | `155` (`155 + 0`) | `62` (`52 + 10`) | `-60.0%` |
| `N03-3` | `1024×1024` | `64×64` (`16×16` blocks) | `7` | `perm=4, restore/blk=4` | `297` (`297 + 0`) | `118` (`98 + 20`) | `-60.3%` |
| **Total** | | | | | **`524`** | **`208`** | **`-60.3%`** |

## Native Safe Bean v2 Artifacts

- `reference.sbean`, `baseline.sbean`, `baselines/baseline_N03-{1,2,3}.sbean`
- `examples/improved_N03-{1,2,3}.sbean`
- Internal verification tables (`baseline.json`, `examples/improved_candidate.json`) are kept strictly for cross-check regression against `.sbean` lowering.

## Formal Verification (Lean 4.14.0)

- Module: `RaceToZero.N03Competitive` (`checkers/lean/RaceToZero/N03Competitive.lean`)
- Soundness theorem: `RaceToZero.N03Competitive.checkCase_sound` (proves bijection, nonzero preservation, output restoration `restoreOrder_perm_eq`, and exact total block-transfer cost).
- Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.

## Local Search & Replay

```bash
python3 challenges/N03/v2/search_n03_v2.py --emit-sbean out/
python3 -m checkers.bean.sbean check out/candidate_N03-1.sbean
python3 -m checkers.replay --input out/candidate_N03-1.sbean
```
