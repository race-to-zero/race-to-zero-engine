# O02 (v1) — Competitive Top-k Comparator Networks

Clean-room Apache-2.0 combinational comparator-network competition with universal Lean 4.14.0 verification via **Knuth's 0-1 Principle** + **Compositional `TopKCert` Soundness** (`RaceToZero.O02TopK`, zero `sorry`, zero `native_decide`, zero custom axioms).

## Frozen Cases & Verified Results

| Case | `(N, k)` | Bubble-Select Baseline | Pruned Split-Merge Verified | Reduction |
|---|---|---:|---:|---:|
| `O02-1` | `(16, 3)` | `42` | `35` | `-16.7%` |
| `O02-2` | `(32, 5)` | `145` | `102` | `-29.7%` |
| `O02-3` | `(64, 8)` | `476` | `292` | `-38.7%` |
| **Total** | | **`663`** | **`429`** | **`-35.3%`** |

## Local Search Entrypoint

```bash
python3 challenges/O02/v1/search_o02_v1.py
```
