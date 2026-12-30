# Discovery Novelty, Prior-Art, and Mathematical Audit (P1)

**Audit date:** 2026-12-29  
**Pinned source commits:**
- `open-algorithm-agents` (`origin/main`): `5becbe2c9f0b2beb55d7ddf362d4b4f26ac647fd`
- `race-to-zero-engine` (`HEAD`): `3401131813354116a503a9f035de421b6a7436de`
- `origin/competition-data` (`events/ledger.jsonl`): `23233cff7fd19e6d24dba73dbc201155c9b03204`

**Companion artifacts:**
- Structured classifications: [`challenges/provenance/discovery_classifications.json`](../challenges/provenance/discovery_classifications.json)
- Validator & CLI: [`tools/discovery_provenance.py`](../tools/discovery_provenance.py)
- Test suite: [`tests/test_discovery_provenance.py`](../tests/test_discovery_provenance.py)

> **Core Governance Principle:** Beating a shipped reference establishes a `VERIFIED_IMPROVEMENT` inside a frozen contract — it **never** establishes scientific novelty, global optimality, causal training executability, or GPU speedup.

---

## 1. Orthogonal Scientific Provenance Taxonomy (Summary of 38 Audited Cases)

| Classification | Count | Meaning |
|---|---:|---|
| `VERIFIED_IMPROVEMENT` | **38** | Formally replayed improvement strictly beating naive baseline and shipped reference on the frozen contract |
| `KNOWN_RESULT_REPRODUCED` | **1** | Matches a verified primary published bound (`ML002-3`: Hopcroft & Kerr 1971, `<2,4,4>` rank 26) |
| `NEW_INSTANCE_RECORD` | **0** | Requires a verified primary published bound strictly beaten under the exact same cost model |
| `GENERALISED_CONSTRUCTION` | **0** | Requires a verified parameterized family construction tested at larger scales |
| `CERTIFIED_LOWER_BOUND` | **0** | Requires a merged, axiom-clean Lean universal lower-bound proof |
| `PROVEN_OPTIMAL` | **0** | Requires `CERTIFIED_LOWER_BOUND`, zero gap, and completed falsification sign-off (`ML061`/`ML062` remain pending) |
| `NOVELTY_UNDER_REVIEW` | **10** | Open prior-art or structural review (`ML014-2,3`, `ML042-2,3`, `ML061-1..3`, `ML062-1..3`) |
| `INDEPENDENTLY_REVIEWED_RESEARCH_ADVANCE` | **0** | Requires independent replication, independent review sign-off, and record/generalization/lower-bound proof |

All 38 records carry `independent_replication_status: "single_operator_lean_replayed"`, `measured_gpu_speedup: false`, and `hardware_speedup_claimed: false`.

---

## 2. Investigation A — Joint Forward/Backward Bilinear Decomposition (`ML014-2`, `ML014-3`)

### Verified Mathematical & Causal-Executability Findings

Canonical tensor layout derived from `challenges/ML014/v1/cases.json` (`Y = XW`, `dX = dY W^T`, `dW = X^T dY` for `(B, I, O)`):
- **`ML014-1` (reference context, `(2,2,2)`, shape `(8,8,12)`):** `X=a[0..3]`, `dY_a=a[4..7]`, `W=b[0..3]`, `dY_b=b[4..7]`; `Y=c[0..3]`, `dX=c[4..7]`, `dW=c[8..11]`. Reference rank `21` (naive `24`): `7` pure-forward, `14` pure-backward, **`0` causal-leak terms**.
- **`ML014-2` (`PR #1050`, `Chokyotager`, `(2,3,2)`, shape `(10,10,16)`, naive `36` → ref `33` → submitted `31`):**
  - `X=a[0..5]`, `dY_a=a[6..9]`, `W=b[0..5]`, `dY_b=b[6..9]`; `Y=c[0..3]`, `dX=c[4..9]`, `dW=c[10..15]`.
  - Exact rational tensor equality verified (`denom=1`, coeffs `{-1, +1}`, factor adds `142`, `u+v+w_out=157 <= 254`).
  - **Causal leak count: `15 / 31` rank-1 bilinear terms** mix gradient-dependent `dY` inputs (`8` via `dY` in `a[6..9]`, `7` via `dY` in `b[6..9]`) into terms with nonzero forward-`Y` output coefficients (`12` of those `15` also write to `dX`/`dW`).
  - Output split: `3` only-`Y` (all `3` use `dY`!), `13` only-bwd, `15` both `Y` and bwd. Pure-forward terms: **`0`**. Quadratic `dY*dY` terms: **`0`**.
  - Example leaking terms: `t[1]` (`v` uses `b[6], b[8]`, `w` writes `c[2]`), `t[2]` (`u` uses `a[6], a[7]`, `w` writes `c[3]`), `t[4]` (`u` uses `a[6..9]`, `w` writes `c[1]`).
  - All `dY`-into-`Y` contributions cancel algebraically to exact `0` across the 31 terms, **yet dropping the 15 leaking terms corrupts `11 / 12` nonzero tensor entries of `Y`**.
  - Ghost term indices: `[1, 2, 4, 6, 8, 11, 13, 15, 16, 18, 19, 21, 24, 25, 27]`.
- **`ML014-3` (`PR #1054`, `Chokyotager`, `(2,3,3)`, shape `(12,15,21)`, naive `54` → ref `45` → submitted `43`):**
  - `X=a[0..5]`, `dY_a=a[6..11]`, `W=b[0..8]`, `dY_b=b[9..14]`; `Y=c[0..5]`, `dX=c[6..11]`, `dW=c[12..20]`.
  - Exact rational tensor equality verified (`denom=1`, coeffs `{-1, +1}`, factor adds `189`, `u+v+w_out=211 <= 408`).
  - **Causal leak count: `16 / 43` rank-1 bilinear terms** mix `dY` inputs (all `16` via `dY` in `a[6..11]`, `0` via `b[9..14]`) into terms with nonzero forward-`Y` output coefficients (`12` of those `16` also write to `dX`/`dW`).
  - Output split: `5` only-`Y`, `21` only-bwd, `17` both `Y` and bwd. Pure-forward terms: **`1`**. Quadratic `dY*dY` terms: **`0`**.
  - All `dY`-into-`Y` contributions cancel algebraically to `0`, **yet dropping the 16 leaking terms corrupts `12 / 18` nonzero tensor entries of `Y`**.
  - Ghost term indices: `[2, 3, 5, 6, 8, 13, 15, 21, 22, 23, 24, 27, 35, 36, 37, 38]`.
  - Structural signature: `28` terms touch `Y` and/or `dX` (analogous to stacking `[X; dY] W` of shape `<4,3,3>`), `16` terms touch `dW`, and `1` term (`('X','W','YdXdW')`) overlaps all three outputs (`28 + 16 - 1 = 43`).

### Verified Facts vs. Open Novelty Questions

- **Verified facts:** Both submissions are exact decompositions of the *simultaneous* bilinear map `(X, W, dY) -> (Y, dX, dW)`. **Neither submission is causally executable** in neural-network training because `Y` must be computed before `dY = dL/dY` exists; neither may claim a causal training-step multiplication reduction. Independent separate-pass bounds are `3 × R(<2,3,2>) = 3 × 11 = 33` (Alekseyev 1985) and `3 × R(<2,3,3>) <= 3 × 15 = 45` (Hopcroft & Kerr 1971).
- **Open novelty questions:** Whether algebraic tensor rank `<= 31` for `(2,3,2)` and `<= 43` for `(2,3,3)` is previously known in simultaneous / shared-factor bilinear complexity literature (and specifically whether causal *backward-only* sharing of `dY` between `dX` and `dW` achieves `< 22` or `< 30`). Notice also `ML014-3`'s 28 `(Y, dX)` terms compare to Smirnov (2013)'s `<3,3,4>` rank-29 upper bound (F₂ lower bound 27; verify journal citation before upgrading).
- **Recommendation:** Any future competitive training-relevant bilinear race (`ML014` v2) must enforce a **causal executability constraint** separating forward terms `(X, W -> Y)` from backward terms sharing `(X, W, dY -> dX, dW)`.

---

## 3. Investigation B — Non-Power-of-Two Hadamard Transforms (`ML042-2`, `ML042-3`)

### Verified Structural & Equivalence Findings

All three `ML042` matrices satisfy `H H^T = n I_n` and match **Paley Type-I** construction with `diag = +1` and circulant core `Q_{i,j} = legendre(i - j, p)` for prime `p = n - 1 ≡ 3 (mod 4)` (`p = 7, 11, 19`).

| Case | Order | Naive `n(n-1)` | Shipped Ref | Greedy Pair-CSE | Row-Diff | Submitted | Depth | Max `L_1` | Max `\|coeff\|` | `n log_2 n` | Ratio |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `ML042-1` | 8 | 56 | 38 | 32 | 35 | *(no PR)* | 5 (ref) | 8 (ref) | 1 | 24.00 | — |
| `ML042-2` (`PR #1275`) | 12 | 132 | 82 | 57 | 77 | **48** | **4** | **12** | 1 | 43.02 | 1.116× |
| `ML042-3` (`PR #1274`) | 20 | 380 | 218 | 145 | 209 | **108** | **6** | **20** | 1 | 86.44 | 1.249× |

- **`ML042-2` (`H_12`, 48 ops = 25 `add` + 23 `sub`, 0 zero/dead nodes):** Exact **4-stage × 12-op** layered circuit:
  - Depth 1 (12 ops): 6 disjoint input butterfly pairs `(0,5), (1,6), (2,9), (3,10), (4,11), (7,8)`. Notably, it does **not** isolate border index `0` as in Paley's border+circulant split (reflecting the 5-transitive `M_12` symmetry of `H_12`).
  - Depth 2 (12 ops): combines depth-1 nodes exclusively (`L_1 = 4`).
  - Depth 3 (12 ops): combines 12 depth-1 and 12 depth-2 operands (`L_1 = 6`).
  - Depth 4 (12 ops): 6 disjoint complementary output butterfly pairs (`5` `add/sub` pairs + `1` reversed `sub` pair, `L_1 = 12`).
- **`ML042-3` (`H_20`, 108 ops = 54 `add` + 54 `sub`, 0 dead nodes, 1 zero node `t106`):**
  - Depth profile: `{1: 21, 2: 22, 3: 20, 4: 22, 5: 20, 6: 3}`; `10` depth-1 `add/sub` input pairs; `5` complementary output pairs (`4` `add/sub` + `1` reversed).
  - **2 wasted ops identified:** `t106 = sub(in[0], in[0]); t107 = sub(t106, t68); out[5] = t107` exists solely to negate `t68` (since `checkLinearDAGWitness_sound` lacks unary `neg`). Up to one output sign negation, the exact same transform uses **106 ops** (`1.226×` of `n log_2 n`).

### Literature Context & Open Novelty Questions

- **Primary references verified:** Yarlagadda & Hershey (1997), *Hadamard Matrix Analysis and Synthesis* (Kluwer); Ashkboos et al. (2024), *QuaRot* (`arXiv:2404.00456`); Tseng et al. (2024), *QuIP#* (ICML 2024, `arXiv:2402.04396`). Non-power-of-two orthogonal rotations (`H_12`, `H_20`, etc.) directly motivate Kronecker-factored Hadamard rotations in quantized LLM inference (`H_{2^k} ⊗ H_12`, `H_{2^k} ⊗ H_20`).
- **References requiring direct page-level verification before citing numerically:** Agaian, Sarukhanyan, Egiazarian, & Astola (2011), *Hadamard Transforms* (SPIE Press PM207) — a secondary abstract snippet cites **60 add/sub ops** for a 12-point FHT; Morgenstern (1973), *J. ACM*, gives the `(1/2) n log_2 n` bounded-coefficient lower bound (`21.5` for `n=12`, `43.2` for `n=20`).
- **Open novelty questions:** Whether `48` ops (depth 4, `|coeff|=1`) for `H_12` or `106/108` ops (depth 6, `|coeff|=1`) for `H_20` strictly beats the best published exact linear-circuit counts, and whether the pair-butterfly structure generalizes to larger Paley orders (`28, 32, 44, ...`) or Kronecker products useful in quantized NN layers. Both remain `NOVELTY_UNDER_REVIEW`, not `NEW_INSTANCE_RECORD`.

---

## 4. Investigation C — Quantized Linear Circuits (`ML034`, `ML005`, `ML006`, `ML007`, `ML010`)

Every submitted circuit was parsed and verified for exact integer matrix-vector equality against `cases.json`. Strong pure-Python baselines were implemented and evaluated: naive unsigned binary, naive signed-digit NAF, greedy signed 2-term pair-CSE (`cse`), shift-aware signed pair-CSE (`mcm`), and greedy Hamming row-difference (`rdiff`, ternary/binary only).

| Case | Shape | `nnz` (%) | Rank | Dup Rows | Naive | Ref | Bin | NAF | Greedy CSE | Shifted MCM | Row-Diff | **Sub** (PR) | Gap vs Best Baseline | `shl_t` (interm) | Depth / `L_1` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `ML034-1` | 12×12 | 92 (63.9%) | 12 | 0 | 183 | 157 | 182 | 167 | 112 | 123 | — | **103** (`#1072`) | −9 (8.0%) | 0 | 7 / 44 |
| `ML034-2` | 16×16 | 146 (57.0%) | 16 | 0 | 260 | 231 | 256 | 233 | 136 | 153 | — | **124** (`#1073`) | −12 (8.8%) | 3 | 10 / 55 |
| `ML034-3` | 24×24 | 157 (27.3%) | 22 | 0 | 302 | 267 | 279 | 264 | 165 | 180 | — | **154** (`#1076`) | −11 (6.7%) | 0 | 9 / 45 |
| `ML005-1` | 16×16 | 137 (53.5%) | 16 | 0 | 121 | 87 | 121 | 121 | 73 | 73 | 101 | **71** (`#1053`) | −2 (2.7%) | 0 | 6 / 10 |
| `ML005-2` | 32×32 | 290 (28.3%) | 29 | 0 | 261 | 158 | 261 | 261 | 118 | 118 | 136 | **109** (`#1140`) | −9 (7.6%) | 0 | 7 / 14 |
| `ML005-3` | 64×64 | 298 (7.3%) | 57 | 0 | 237 | 185 | 237 | 237 | 155 | 155 | 173 | **149** (`#1047`) | −6 (3.9%) | 0 | 8 / 9 |
| `ML006-1` | 32×16 | 248 (48.4%) | 16 | 0 | 217 | 126 | 217 | 217 | 109 | 109 | 110 | **92** (`#1100`) | −17 (15.6%) | 0 | 6 / 12 |
| `ML006-2` | 48×24 | 307 (26.6%) | 24 | 0 | 261 | 179 | 261 | 261 | 139 | 139 | 157 | **129** (`#1141`) | −10 (7.2%) | 0 | 6 / 9 |
| `ML006-3` | 64×32 | 351 (17.1%) | 32 | 0 | 288 | 215 | 288 | 288 | 174 | 174 | 182 | **162** (`#1052`) | −12 (6.9%) | 0 | 7 / 10 |
| `ML007-1` | 16×16 | 256 (100%) | 16 | 0 | 240 | 128 | 240 | 240 | 83 | 83 | 77 | **74** (`#1069`) | −3 (3.9%) | 0 | 6 / 16 |
| `ML007-2` | 32×32 | 288 (28.1%) | 31 | 0 | 256 | 177 | 256 | 256 | 128 | 128 | 128 | **114** (`#1089`) | −14 (10.9%) | 0 | 5 / 9 |
| `ML007-3` | 48×48 | 336 (14.6%) | 43 | 5 | 288 | 209 | 288 | 288 | 154 | 154 | 141 | **140** (`#1068`) | −1 (0.7%) | 0 | 5 / 7 |
| `ML010-2` | 20×20 | 144 (36.0%) | 20 | 0 | 135 | 117 | 124 | 124 | 89 | 89 | 120 | **82** (`#1259`) | −7 (7.9%) | 0 | 4 / 10 |
| `ML010-3` | 24×24 | 209 (36.3%) | 24 | 0 | 191 | 176 | 185 | 185 | 130 | 130 | 173 | **117** (`#1290`) | −13 (10.0%) | 0 | 4 / 12 |

### Interpretation: Instance Structure vs. General Synthesis

- **Verified facts:** While headline drops vs. shipped references look large (`ML034-2`: `231 → 124`, `ML005-2`: `158 → 109`), a simple greedy signed pair-CSE baseline **immediately captures most of the gain** (`260 → 136` on `ML034-2`, `261 → 118` on `ML005-2`, leaving only 12 and 9 ops respectively).
- **Instance-specific structure dominates:** Across all 14 cases, only `ML034-2` shifts intermediate sums (`shl_t = 3`); the remaining 13 shift only inputs or zero times. In `ML007-3`, `5` duplicate/negated rows drive `rdiff = 141` (1 op from submitted `140`). In `ML006-3`, `17` output nodes are directly reused to build later rows.
- **Classification:** Strictly `VERIFIED_IMPROVEMENT` (not `NOVELTY_UNDER_REVIEW` or `NEW_INSTANCE_RECORD`). Standard ILP/SAT/Hcub/CMM synthesis baselines were not yet run, and no general algorithmic advance over classical CSE/MCM is demonstrated.

---

## 5. Investigation D — Attention & Memory Scheduling (`A01`, `ML017`, `ML018`, `ML047`, `ML055`)

All inspected schedules were replayed against frozen `cases.json` graphs. **Every single ledger score matches `loads + stores + recomputes` with the first computation of every node charged `0`.**

| Case (PR) | Nodes (In/Out) | Cap | Base | Ref | **Sub Cost** | Loads | Stores | **Uncharged 1st Comp** | Recomp (`count`) | Total Incl. 1st Comp | Peak |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `A01-3` (`#1129`) | 50 (4/3) | 8 | 325 | 215 | **82** | 36 | 20 | 46 | 26 (26) | 128 | 8/8 |
| `ML017-1` (`#1258`) | 38 (10/6) | 15 | 384 | 297 | **104** | 72 | 32 | 40 | 0 (0) | 144 | 15/15 |
| `ML018-3` (`#1300`) | 68 (12/8) | 18 | 798 | 296 | **156** | 108 | 44 | 80 | 4 (4) | 236 | 18/18 |
| `ML047-1` (`#1082`) | 40 (8/8) | 7 | 222 | 162 | **117** | 72 | 40 | 32 | 5 (5) | 149 | 7/7 |
| `ML047-2` (`#1083`) | 52 (10/10) | 8 | 292 | 212 | **147** | 90 | 50 | 42 | 7 (7) | 189 | 8/8 |
| `ML047-3` (`#1084`) | 58 (11/11) | 9 | 324 | 229 | **159** | 96 | 55 | 47 | 8 (8) | 206 | 9/9 |
| `ML055-1` (`#1085`) | 48 (6/3) | 7 | 339 | 239 | **132** | 84 | 30 | 42 | 18 (18) | 174 | 7/7 |
| `ML055-2` (`#1086`) | 56 (6/3) | 8 | 369 | 249 | **121** | 66 | 35 | 50 | 20 (20) | 171 | 8/8 |
| `ML055-3` (`#1087`) | 62 (6/3) | 8 | 428 | 293 | **136** | 78 | 35 | 56 | 23 (23) | 192 | 8/8 |

### Contract-Fidelity Gaps vs. Real Transformer Execution

1. **Uncharged first computation:** All 5 families omit initial compute cost (`40`–`80` units per case), inflating apparent IO savings relative to total compute+IO.
2. **Extreme synthetic IO:recompute ratios:** `A01`, `ML047`, and `ML055` set `load=6, store=5, recompute=1` (an **11:1** round-trip ratio) with **uniform tile size `1`**. `ML017` and `ML018` set `load_unit=2, store_unit=2`, making size-3 tiles (`S/P/dP/dS`) cost `12` round-trip vs. `1` recompute (**12:1**).
3. **Zero recomputation in `ML017-1`:** The `297 → 104` drop performs **0 recomputations** and simply packs intermediates within `capacity=15` (storing only 2 intermediates, IDs `15` and `16`).
4. **Omitted GPU & semantic constraints:** No warp/CTA synchronization barriers, no kernel-launch overhead, no SRAM bank conflicts or alignment/fragmentation, no double-buffering/async copy overlap, no register pressure, no online-softmax running-max/logsumexp numerical stability, no autograd/BF16/FP32 rounding semantics.
5. **Hardware disclaimer:** Every race in this group carries `contract_classification: "scheduling_abstraction"` and `semantic_verifier_status: "tile_plan_only"`. **Modeled schedule cost reductions are NEVER measured GPU speedups** and cannot be extrapolated directly into Bean kernels without full semantic lowering and paired GPU timing.

---

## 6. Investigation E — Rectangular GEMM Calibration (`ML002-3`)

- **Submission:** `PR #1051` (`Chokyotager`, `RTZ-001051`, `8436a0c1c13d`), `ml002-v1-case3-opt-26`.
- **Verification:** Exact match against canonical `<2,4,4>` matrix-multiplication tensor (`n_a=8, n_b=16, n_c=8`, `denom=1`, coeffs `{-1, +1}`, factor+output adds `33 + 46 + 53 = 132 <= 208`). Reduces naive `32` → shipped block-Strassen reference `28` → **`26`**.
- **Prior art:** **J. E. Hopcroft and L. R. Kerr (1971)**, *"On Minimizing the Number of Multiplications Necessary for Matrix Multiplication"*, *SIAM Journal on Applied Mathematics* 20(1):30–36. Their non-commutative `<p, 2, n>` construction uses `ceil((3pn + max(n, p))/2)` multiplications. For `p = 4, n = 4` (`<4,2,4>`, cyclically equivalent to `<2,4,4>`), this yields **`ceil((48 + 4)/2) = 26`** (likewise `14` for `<2,2,4>` and `11` for `<2,3,2>`, matching Alekseyev 1985's exact bound).
- **Calibration role:** Canonical **`KNOWN_RESULT_REPRODUCED`** (alongside `VERIFIED_IMPROVEMENT`). Demonstrates why a `28 → 26` reduction over a shipped reference earns zero novelty credit. No Lean lower-bound proof exists yet, so `PROVEN_OPTIMAL` is not assigned.

---

## 7. Investigation F — Polynomial Orthogonalization (`ML061-1..3`, `ML062-1..3`)

Exact rational endpoint checks, high-resolution derivative-bisection supremum error checks, and a pure-Python **Remez exchange** minimax audit were run on all 6 submissions.

| Case (PR) | `[σ_min, 1]` | `ε` | Base | Ref | **Sub Cost** | Degs (Comp. Deg) | Sub Max Err | Alt. Extrema | Optimal Comp. Err | Unconstrained `cost-1` Max Deg & Remez LB | Best Comp. at `cost-1` | Pure Cubic / Quintic Cost |
|---|---|---:|---:|---:|---:|---|---:|---:|---:|---|---|---|
| `ML061-1` (`#1033`) | `[0.25, 1]` | `0.05` | 10 | 8 | **5** | `[3,5]` (15) | `0.017215` | 7 | `0.017177` | deg 9: `0.045074` (≤ `ε`) | `[3,3]`: `0.068621` | `6` / `6` |
| `ML061-2` (`#1036`) | `[0.15, 1]` | `0.08` | 12 | 11 | **5** | `[3,5]` (15) | `0.074240` | 7 | `0.074182` | **deg 9: `0.143274` (> `ε`)** | `[3,3]`: `0.182838` | `6` / `6` |
| `ML061-3` (`#1034`) | `[0.08, 1]` | `0.10` | 14 | 12 | **7** | `[3,3,5]` (45) | `0.036429` | 13 | `0.036341` | deg 27: `0.054475` (≤ `ε`) | `[5,5]`: `0.101296` | `8` / `9` |
| `ML062-1` (`#1035`) | `[0.20, 1]` | `0.02` | 12 | 10 | **6** | `[3,3,3]` (27) | `0.009415` | 9 | `0.009341` | deg 15: `0.019418` (≤ `ε`) | `[3,5]`: `0.035417` | `6` / `6` |
| `ML062-2` (`#1037`) | `[0.12, 1]` | `0.02` | 14 | 11 | **7** | `[3,3,5]` (45) | `0.009865` | 13 | `0.009794` | deg 27: `0.015425` (≤ `ε`) | `[5,5]`: `0.039417` | `8` / `9` |
| `ML062-3` (`#1038`) | `[0.06, 1]` | `0.05` | 18 | 14 | **8** | `[3,3,3,3]` (81) | `0.025038` | 17 | `0.024979` | deg 45: `0.029111` (≤ `ε`) | `[3,3,5]`: `0.073471` | `8` / `9` |

### Verified Facts vs. Literature & Publishability

- **Exact match to minimax equioscillating composition:** Every submitted schedule hits alternating equioscillating extrema (`7, 7, 13, 9, 13, 17`) matching per-step Remez minimax composition to `~10⁻⁴` (quantized to `scale=10000`).
- **Primary literature context (verified):**
  - **Amsel, Persson, Musco, & Gower (2025)**, *The Polar Express: Optimal Matrix Sign Methods and Their Application to the Muon Algorithm* (`arXiv:2505.16932`): establishes minimax polynomial compositions for Muon orthogonalization.
  - **Grishina, Smirnov, & Rakhuba (2025)**, *Accelerating Newton–Schulz Iteration for Orthogonalization via Chebyshev-type Polynomials* (CANS, `arXiv:2506.10935`): applies Chebyshev alternance / Remez optimal odd polynomials to Muon and Stiefel retraction.
  - **Du & Su (2026)**, *Polar Switch: Fast Muon Orthogonalization with Polynomial Circuits* (`arXiv:2610.26742`): generalizes beyond `(deg+1)/2` evaluation cost via non-uniform polynomial circuits reaching degree `2^{k+1}+1` under FLOP budgets and half-precision rounding constraints.
- **Publishability assessment:** The *polynomial schedules themselves* rediscover the per-step equioscillating minimax paradigm of Polar Express / CANS (note that mixed `[3,5]` / `[3,3,5]` beats pure cubic and pure quintic on `ML061-1,2,3` and `ML062-2` under exact cost `(d+1)/2`, though `Polar Switch` already generalizes circuit evaluation and BF16 stability is unverified here). The strongest **potentially independently publishable** contribution is the **formal rational-certificate lower-bound verification method** over continuous odd-polynomial compositions — notably for `ML061-2` (where unconstrained de la Vallée-Poussin already rules out degree 9: `0.143274 > 0.08`) and especially the harder 5 cases (`ML061-1,3`, `ML062-1..3`) where unconstrained degree `max_deg(cost-1)` achieves `< ε` (and `ML061-3` `[5,5]` misses `0.10` by only `0.001296`).
- **Optimality status:** All 6 remain **`VERIFIED_IMPROVEMENT` + `NOVELTY_UNDER_REVIEW`**, **NOT `CERTIFIED_LOWER_BOUND` or `PROVEN_OPTIMAL`**, pending final Lean proofs and falsification sign-off.

---

## 8. Reproducible Verification Commands

```bash
python3 tools/discovery_provenance.py --check --summary
python3 -m unittest tests/test_discovery_provenance.py -v
```
