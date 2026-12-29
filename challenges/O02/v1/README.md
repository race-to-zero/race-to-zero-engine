# O02 (v1) — Competitive Top-k Comparator Networks

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 combinational comparator-network competition with universal Lean 4.14.0 verification via **Knuth's 0-1 Principle** + **Compositional `TopKCert` Soundness** (`RaceToZero.O02TopK`, zero `sorry`, zero `native_decide`, zero custom axioms). Public submissions use **native Safe Bean v2 (`#@kind alg`)** (`network` + compositional `cert`).

## Frozen Cases & Verified Results

| Case | `(N, k)` | Bubble-Select Baseline | Pruned Split-Merge Verified | Reduction |
|---|---|---:|---:|---:|
| `O02-1` | `(16, 3)` | `42` | `35` | `-16.7%` |
| `O02-2` | `(32, 5)` | `145` | `102` | `-29.7%` |
| `O02-3` | `(64, 8)` | `476` | `292` | `-38.7%` |
| **Total** | | **`663`** | **`429`** | **`-35.3%`** |

## Native Safe Bean v2 Artifacts

- `reference.sbean`, `baseline.sbean`, `baselines/baseline_O02-{1,2,3}.sbean`
- `examples/improved_O02-{1,2,3}.sbean`
- Internal verification tables (`baseline.json`, `examples/improved_candidate.json`) are kept strictly for cross-check regression against `.sbean` lowering.

## Local Search & Replay

```bash
python3 challenges/O02/v1/search_o02_v1.py --emit-sbean out/
python3 -m checkers.bean.sbean check out/candidate_O02-1.sbean
python3 -m checkers.replay --input out/candidate_O02-1.sbean
```
