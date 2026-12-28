# Race to Zero · Lean 4 Checkers

Pure core Lean 4 formal checkers for the Race to Zero tutorials and the pilot
A01 causal SDPA training tile-plan contract.

- **Pinned Lean toolchain:** `leanprover/lean4:v4.14.0` (`lean-toolchain`).
- **Upstream version delta:** Upstream [`Chokyotager/Bean`](https://github.com/Chokyotager/Bean)
  uses Lean `v4.36.0`. These standalone checkers intentionally have zero
  Mathlib, Bean, or external dependencies and do not share `.olean` artifacts
  with Bean.
- **Axiom hygiene:** Zero `sorry`, zero custom axioms, zero `native_decide`.
  Every theorem depends only on standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`), enforced fail-closed by `check_axioms.py`.

## Modules

| Module | Contract | Key soundness theorem |
|---|---|---|
| `RaceToZero.N03` | `demo-spmv` (8-row sparse matrix, 3-block LRU cache) | `checkN03_sound`, `checkN03_full_sound`, `lruStep_preserves_wf` |
| `RaceToZero.A01Tutorial` | `demo-causal` (512 rows, `≤ 12` bands in `{16,32,64}`) | `checkBands_sound` |
| `RaceToZero.M03` | `demo-ternary` (16×32 exact integer `y = W x`, `≤ 96` add/sub ops) | `checkM03_sound` |
| `RaceToZero.A01Training` | `a01-training-tile` (forward `O` + backward `dQ/dK/dV` tile coverage, order, memory/launch caps, scalar MACs) | `allLowerTriPairsCovered_sound`, `checkA01Training_sound` |
| `RaceToZero.AxiomCheck` | `#print axioms` manifest checked by `check_axioms.py` | — |

## Build and Replay Commands

From `/data/RaceToZero/repos/open-algorithm-agents`:

```bash
# 1. Build all Lean checkers
(cd checkers/lean && lake build)

# 2. Enforce axiom hygiene across all exported theorems
python3 checkers/lean/check_axioms.py

# 3. Replay a bounded JSON plan (data-only snippet, isolated temp dir)
python3 -m checkers.replay --input plan.json

# 4. Run positive, negative, adversarial, and axiom tests
python3 -m unittest tests/test_checkers.py -v
```

Example plan payload (`demo-causal`):

```json
{"race_id":"demo-causal","spec_version":1,"parent_id":null,"plan":{"heights":[64,64,64,64,32,32,32,32,32,32,32,32]}}
```

## Proved Guarantees vs Remaining Trust Boundary

**Proved in Lean 4 kernel:**
- `N03`: Valid permutation of `0..7` and exact LRU miss counts for the baseline
  (`21`), example (`12`), duplicate rejection, and staircase trials
  `1, 3, 5, 61, 74, 472, 781, 1235`.
- `A01Tutorial`: Band count `≤ 12`, heights in `{16,32,64}`, exact contiguous
  disjoint coverage of `[0, 512)`, and exact slot sum (`147456` → `143360`).
- `M03`: Exact equivalence `evalProg p x = some (matVec m03W x)` for **every**
  arbitrary-precision integer input vector `x` of length 32, acyclicity, and
  operation count (`80` → `48`).
- `A01Training`: Exact causal pair coverage with multiplicity `1` (no missing
  pairs or duplicate writes) in both forward and backward tile lists, explicit
  reduction order (`kMajor` / `qMajor`), per-tile working SRAM cap, launch cap,
  and exact forward+backward scalar contraction MAC count (including padded work
  and optional `Q K^T` recomputation).

**Trusted / outside this Lean proof:**
- Lean 4.14.0 kernel, Lake build tool, and host OS/Python runtime.
- `checkers/replay.py` JSON parsing and receipt formatting (the generated
  data-only Lean snippet is always kernel-checked and axiom-checked).
- Receipt signing is NOT performed locally (`receipt_sha256` is an unsigned
  digest; production receipts require an external operator key outside workers).
- N03 optimality across all 40,320 permutations (minimum `12`, `17` ties) is
  established by external exhaustive enumeration, not proved inside Lean.
- No tutorial establishes optimality for `demo-causal` or `demo-ternary`, nor
  any GPU latency claim.
- `A01Training` does **not** prove BF16/FP32 floating-point rounding or error
  bounds, softmax (`exp`, `max`, `sum`, division), `1/sqrt(D)` scaling, `dS`
  elementwise arithmetic, HBM/cache traffic, vendor CUDA/PTX compilation, or
  host preparation hooks.
- Bean / CuBeans lowering and strict translation checks live separately in
  `checkers/bean/`.
