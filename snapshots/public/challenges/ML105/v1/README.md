# ML105 (v1) — Multi-branch causal prefix-tree attention forest mask cover (16, 32, 48)

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Lifecycle / Headroom status:** `optimal` / `PROVEN_OPTIMAL`
- **Executable scope:** Causal multi-branch prefix-conditioned attention masks scaling to 16x16 (2 branches), 32x32 (4 branches), and 48x48 (6 irregular branches [6,10,7,9,8,8]) with multi-token per-branch global prefixes, causal sliding window radius 2, and full+partial rectangular tiles up to 4x8/8x4. HONEST MODEL LIMITATION: DynamicMaskCover's docQ[q]==docK[k] check partitions tokens into disjoint equivalence classes, so each branch carries its own pinned KV-prefix replica (strict zero cross-branch leakage) rather than a single shared-root ancestor DAG edge across distinct doc_ids.
- **Headroom note:** All 3 cases formally proved optimal in pure core Lean 4.14.0 (upper = lower = 666). Shipped reference earns 0 pts; archived and excluded from bot search.
- **Verifier theorem:** `RaceToZero.Families.DynamicMaskCover.checkDynamicMaskCover_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Exact discrete attention-mask tile cover cost only; does not execute floating-point softmax or attention kernels. Models disjoint per-branch KV-prefix replicas because docQ==docK enforces equivalence classes.
- **Lower-bound replay:** `cd checkers/lean && lake build RaceToZero.LowerBoundCerts && python3 check_axioms.py` (shipped reference earns `0` pts; archived and excluded from bot search)

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Modeled tile area + build/metadata/partial-predicate overhead`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML105-1` | `max_tiles=512` | `186` | `132` | `110` | `PROVEN_OPTIMAL` | `no` |
| `ML105-2` | `max_tiles=512` | `372` | `264` | `220` | `PROVEN_OPTIMAL` | `no` |
| `ML105-3` | `max_tiles=512` | `594` | `392` | `336` | `PROVEN_OPTIMAL` | `no` |
| **Total** | | **`1152`** | **`788`** | **`666`** | **`PROVEN_OPTIMAL`** | **`no`** |

## Formally Verified Lower-Bound Theorems

- `ML105-1` (`>= 110`): `RaceToZero.Families.DynamicMaskCoverOptimalCerts.opt_ml105_1`
- `ML105-2` (`>= 220`): `RaceToZero.Families.DynamicMaskCoverOptimalCerts.opt_ml105_2`
- `ML105-3` (`>= 336`): `RaceToZero.Families.DynamicMaskCoverOptimalCerts.opt_ml105_3`

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML105/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML105/v1/reference.sbean
```
