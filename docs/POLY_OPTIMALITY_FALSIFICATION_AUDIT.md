# ML061 / ML062 Polynomial Optimality — Independent Adversarial Falsification Audit

**Audit date:** 2026-12-29  
**Auditor:** Independent adversarial verification (clean-room reconstruction from primary code only; no lower-bound proof files, scripts, certificates, or tests from other workers were read, imported, or reused).  
**Primary sources inspected:**
- `checkers/lean/RaceToZero/Families/CertifiedPolyApprox.lean`
- `checkers/families/certified_poly_approx.py`
- `checkers/bean/sbean.py`
- `checkers/replay.py` (lines 3800–3975)
- `challenges/ML061/v1/cases.json` (`sha256: 9ea5b11f16c1c71bf53d19854ffb5cca1d285248383578b95a73e72d231e7773`)
- `challenges/ML062/v1/cases.json` (`sha256: d6ea59936b012c1a6f3c5bc703eced4f583798ec14909fbd3d4b7311122e6f0c`)
- `open-algorithm-agents` `origin/main` (`5becbe2c9f0b2beb55d7ddf362d4b4f26ac647fd`) submissions `#1033`–`#1038`

**Independent verification harness:** [`tests/test_poly_optimality_adversarial.py`](../tests/test_poly_optimality_adversarial.py) (`python3 -m unittest -v tests/test_poly_optimality_adversarial.py` — 5/5 tests pass in 0.788s).

---

## 1. Executive Summary & Verdicts

All six optimality claims **pass** independent mathematical derivation, exact rational (`fractions.Fraction`) Lagrange-annihilation lower-bound checking across every ordered degree partition, independent multi-start direct numerical optimization, adversarial edge-case fuzzing, and exact rational Bernstein continuous-domain incumbent verification. **No loophole was found in the frozen `ML061`/`ML062` contract or in `CertifiedPolyApprox.lean` / `certified_poly_approx.py` / `sbean.py`.**

| Case | PR | Domain / `eps` | Cheaper Budget `B` | Incumbent Cost | Claimed LB | Independent Exact `Fraction` LB | 60-Digit Bellman Opt | Margin (`LB - eps`) | Best Numerical Err at `B` | Verdict |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| **ML061-1** | #1033 | `[0.25, 1]`, `1/20 = 0.05` | 4 | 5 | 0.068547 | **0.068620895247** (`(3,3)`) | 0.068620895247392 | `+0.018620895` | 0.068621252 (`(3,3)`) | `CONFIRMED_NO_LOOPHOLE`* |
| **ML061-2** | #1036 | `[0.15, 1]`, `2/25 = 0.08` | 4 | 5 | 0.182802 | **0.182837715180** (`(3,3)`) | 0.182837715180240 | `+0.102837715` | 0.182839192 (`(3,3)`) | `CONFIRMED_NO_LOOPHOLE` |
| **ML061-3** | #1034 | `[0.08, 1]`, `1/10 = 0.10` | 6 | 7 | 0.101261 | **0.101296041762** (`(5,5)`) | 0.101296041762239 | `+0.001296042` | 0.101311958 (`(5,5)`) | `CONFIRMED_NO_LOOPHOLE` |
| **ML062-1** | #1035 | `[0.20, 1]`, `1/50 = 0.02` | 5 | 6 | 0.035357 | **0.035417429436** (`(3,5)`) | 0.035417429436023 | `+0.015417429` | 0.035420406 (`(3,5)`) | `CONFIRMED_NO_LOOPHOLE` |
| **ML062-2** | #1037 | `[0.12, 1]`, `1/50 = 0.02` | 6 | 7 | 0.039393 | **0.039417281136** (`(5,5)`) | 0.039417281136179 | `+0.019417281` | 0.039423776 (`(5,5)`) | `CONFIRMED_NO_LOOPHOLE` |
| **ML062-3** | #1038 | `[0.06, 1]`, `1/20 = 0.05` | 7 | 8 | 0.073364 | **0.073470721703** (`(3,3,5)`) | 0.073470721703123 | `+0.023470722` | 0.073497848 (`(3,3,5)`) | `CONFIRMED_NO_LOOPHOLE` |

\* See Section 6 (Scope Limitations): for `ML061-1`, a single odd degree-9 polynomial costs `5` under the frozen contract formula `(d + 1)/2`, so `5` is strictly optimal **inside the contract**. Outside the contract, evaluating that same degree-9 polynomial via Paterson-Stockmeyer requires only **4** matrix multiplications (3 `n×n` + 1 `m×n`).

Every independent exact `Fraction` lower bound is strictly tighter than the claimed lower bound (by `3.5e-5` to `1.1e-4`), lies strictly below the 60-digit Remez optimum (gap `6.47e-14` to `4.49e-13`), and exceeds `epsNum / epsDen` by a positive exact rational margin. Special scrutiny on `ML061-3` confirms the narrow `+0.001296042` margin above `0.10` is completely genuine.

---

## 2. Contract & Checker Alignment Audit

### 2.1 Frozen Specification Parameters (`cases.json`)
All six cases share:
- `domain_scale = 10000`, `domain_hi = 10000` (so upper endpoint is `1`), `target_scale = 1`, `target_coeffs = [1]` (target `g(s) = 1`).
- `odd_only = true`, `max_steps = 16`, `max_degree = 9`, `max_coeff_abs = 10^12`, `work_scale = 10^8`, `max_intervals = 256`.
- Allowed nonzero step degrees: `{1, 3, 5, 7, 9}` with exact cost `stepMatmuls(true, d)`:
  - `d = 1` → `0`
  - `d = 3` → `2`
  - `d = 5` → `3`
  - `d = 7` → `4`
  - `d = 9` → `5`
- Evaluation order in both Lean (`evalComposedPolyQ`) and Python (`compose_enclosures`): `[p_1, p_2, ..., p_T]` evaluates `p_T(...(p_2(p_1(s)))...)`.
- Step-by-step error propagation: `CertifiedPolyApprox.lean` uses exact integer-scaled Taylor remainders (`stepEnclosure`) over a contiguous (optionally overlapping) partition covering `[domainLo/domainScale, domainHi/domainScale]`, with `checkSubinterval` rejecting `hi < lo` and proving `|F(s) - g(s)| <= epsNum / epsDen` for every `s : RatQ` in the domain. `checkers/families/certified_poly_approx.py` matches Lean bit-for-bit (including `Int.tdiv` via `_lean_tdiv`).

### 2.2 Adversarial Edge-Case Audit (`sbean.py`, `certified_poly_approx.py`, `CertifiedPolyApprox.lean`)

| Edge Case | Parser (`sbean.py`) | Production Checker (`certified_poly_approx.py`) | Lean Verifier (`CertifiedPolyApprox.lean`) | Can It Break Lower Bound? |
|---|---|---|---|---|
| Zero polynomial `[0]` | Rejected (`lastNz`) | Rejected (`c[0] must be nonzero`) | Rejected (`lastNz`) | No |
| Trailing zeros / degree inflation `[0, 1, 0, 0]` | Rejected (`lastNz`) | Rejected (`c[3] must be nonzero`) | Rejected (`lastNz`) | No |
| Constant `d = 0` (`[10000]`) | Syntactically parsed | Rejected (`odd_only`: `0 % 2 != 1`) | Rejected (`d % 2 == 1`) | No |
| Even degree (`[0, 0, 10000]`) | Syntactically parsed | Rejected (`odd_only`: `2 % 2 != 1`) | Rejected (`d % 2 == 1`) | No |
| `d = 1` linear scaling (`[0, a]`, `a != 0`) | Accepted | Accepted (cost `0`) | Accepted (cost `0`) | **No** (see §3: exact ratio invariance; real-coefficient bound already absorbs arbitrary nonzero scaling) |
| Chain of `d = 1` steps (`14x(-x) + ML061-1`) | Accepted | Accepted (`16` steps, cost `5`) | Accepted (`16` steps, cost `5`) | No; `17` steps rejected by `max_steps = 16`; `16x(x)` fails error bound (`0.75 > 0.05`) |
| Odd number of `(-x)` flips (`1x(-x) + ML061-1`) | Accepted | Rejected (maps to `-1`, err `~1.98 > 0.05`) | Rejected | No |
| Negative intermediate interval (`(-p_1), (-p_2)`) | Accepted | Accepted (identical output, cost `5`) | Accepted | **No** (handled explicitly in §3 via `(-p_t, -p_{t+1})` symmetry) |
| Zero-crossing odd step (`x - 2x^3` on `[0.25, 1]`) | Accepted | Rejected (err `> 0.05`) | Rejected | **No** (`p_{t+1}(0) = 0` forces `|F(x*) - 1| = 1`) |
| Non-monotonic oscillating step | Accepted | Accepted & soundly bounded (verified: `ML061-1` incumbent step 1 peaks at `~0.9996` near `0.65` and drops to `0.54` at `1.0`) | Accepted & soundly bounded | **No** (IVT applies to any continuous image `[m, M]`) |
| Pure monomial (`[0, 0, 0, 10000]`, i.e., `x^3`) | Accepted | Rejected on error (cost `2`) | Rejected | No (subset of odd degree-3 polynomials) |
| Degenerate interval (`lo == hi`) | N/A | Soundly checks point `[lo/S, lo/S]` (`r0 = 0`); full domain `[1,1]` passes for `x` | Sound (`r0 = 0`, `covOk = true`) | No (all 6 cases have `domainLo < domainHi`) |
| Reversed interval (`hi < lo`) | N/A | Rejected (`False, -1`) | Rejected (`false`) | No |
| Negative / zero `polyScale` | Rejected (`< 1` / non-nat) | Rejected (`min_value=1`) | Rejected (`0 < polyScale`) | No |
| `polyScale > 10^9` | Rejected (`MAX_ALG_POLY_SCALE`) | Rejected (`MAX_POLY_SCALE = 10^9`) | Allowed if `0 < polyScale` | **No** (lower bound holds over all `ℝ`, independent of denominator size) |
| Coefficients `> 10^12` | Rejected (`MAX_ALG_POLY_COEFF_ABS`) | Rejected (`max_coeff_abs = 10^12`) | Rejected (`c.natAbs <= maxCoeffAbs`) | No (lower bound holds for unbounded real coefficients) |
| Degree `> 9` (e.g., `d = 11`) | Rejected (`MAX_ALG_POLY_DEGREE = 9`) | Rejected (`max_degree = 9`) | Rejected (`d <= maxDegree`) | No |
| Step count `> 16` | Rejected at `> 20` | Rejected (`max_steps = 16`) | Rejected (`steps.length <= maxSteps`) | No |

### 2.3 Minor Non-Exploitable Observations
1. **Cross-layer bound asymmetry (fail-closed):** `sbean.py` parses up to `20` steps and allows syntactically valid `d=0`/even-degree `step(...)` statements, deferring `odd_only`, `max_steps=16`, and `max_matmuls` enforcement to `CertifiedPolyApproxChecker` and Lean `checkPolyApproxMeta`. Conversely, Lean checks `0 < polyScale` without enforcing Python's upper bound `polyScale <= 10^9`. Neither weakens soundness or opens any loophole.
2. **Stale `headroom_note` metadata:** `challenges/ML061/v1/cases.json` and `challenges/ML062/v1/cases.json` still reference older reference-to-incumbent numbers (`8 -> 6`, `11 -> 8`, `12 -> 9`, `10 -> 8`, `11 -> 10`, `14 -> 11`) rather than the `origin/main` incumbents (`5, 5, 7, 6, 7, 8`), and still list `lower_bound: null` / `lower_bound_status: "unknown"`.

---

## 3. Independent Mathematical Derivation (From Scratch)

We prove a lower bound over **all** compositions `F = p_T ∘ ... ∘ p_1` of odd polynomials `p_t ∈ ℝ_odd[x]` with `deg(p_t) ∈ {1, 3, 5, 7, 9}` and unbounded real coefficients (`|c_k|` arbitrary, any sign).

### Lemma 1 (Lagrange-Annihilation Bound for Single Odd Polynomial)
Let `d = 2m + 1`, `0 < a <= 1`, and choose any `m + 2` strictly increasing rational nodes `a <= x_0 < x_1 < ... < x_{m+1} <= 1`. Put `u_i = x_i^2` and
```text
w_i = 1 / ∏_{j ≠ i} (u_i - u_j),    α_i = w_i / x_i.
```
For every odd polynomial `p(x) = x Q(x^2)` with `deg(Q) <= m`, the `(m+1)`-st divided difference of `Q` vanishes, giving `∑_{i=0}^{m+1} w_i Q(u_i) = 0`, i.e., `∑_{i=0}^{m+1} α_i p(x_i) = 0`. Writing `p(x_i) = 1 + (p(x_i) - 1)` and applying the triangle inequality gives:
```text
sup_{x ∈ [a, 1]} |p(x) - 1| >= |∑ α_i| / ∑ |α_i| =: lb_d(a; x_0..x_{m+1}).
```
Our test suite verifies the exact identity `∑_{i=0}^{m+1} α_i x_i^{2r+1} = 0` for all `0 <= r <= m` in exact `Fraction` arithmetic at every single node vector across all 61 degree sequences.

### Lemma 2 (Zero-Avoidance, Sign Symmetry, Scaling, and `d = 1` Invariance)
Suppose `sup_{x ∈ [a, 1]} |F(x) - 1| = ε < 1`.
1. **No zero-crossings:** If `y_t(x*) = (p_t ∘ ... ∘ p_1)(x*) = 0` for any `t` and any `x* ∈ [a, 1]`, then because every subsequent `p_k` is odd (`p_k(0) = 0`), we obtain `F(x*) = 0`, forcing `|F(x*) - 1| = 1 > ε`, contradiction.
2. **Sign-flip invariance:** By continuity and the Intermediate Value Theorem (IVT), `y_t([a, 1]) = [m_t, M_t]` does not contain `0`. If `M_t < 0`, replacing `(p_t, p_{t+1})` by `(-p_t, -p_{t+1})` preserves `F` identically (since `p_{t+1}` is odd) and flips the interval to `[-M_t, -m_t] ⊂ (0, ∞)`. So WLOG `0 < m_t <= M_t`.
3. **Interval-ratio recursion (Bellman monotonicity):** Set `c = 2 / (m_t + M_t) > 0`, `q_t(x) = c p_t(x)`, and `h_{t+1}(v) = p_{t+1}((1 + δ) v)` where `δ = (M_t - m_t)/(M_t + m_t) ∈ [0, 1)`. Then `q_t([ρ_{t-1}, 1]) = [1 - δ, 1 + δ]`, so `δ >= ε_{d_t}(ρ_{t-1}) >= lb_{d_t}(ρ_{t-1})`. The rescaled image ratio is `ρ_t = m_t / M_t = (1 - δ)/(1 + δ) <= (1 - lb_{d_t}(ρ_{t-1}))/(1 + lb_{d_t}(ρ_{t-1}))`. Any conservative ceiling `ρ_t^hi >= ρ_t` satisfies `[ρ_t^hi, 1] ⊆ [ρ_t, 1]`, so every subsequent polynomial must still satisfy `sup_{v ∈ [ρ_t^hi, 1]} |h(v) - 1| >= lb_{d_{t+1}}(ρ_t^hi)`.
4. **`d = 1` invariance:** For any `p(x) = α x` with `α ∈ ℝ \ {0}`, `min_{x ∈ [ρ, 1]} |α x| / max_{x ∈ [ρ, 1]} |α x| = ρ`. Thus deleting any number of `d = 1` steps preserves the achievable function class over `ℝ` identically.
5. **Degenerate intervals:** If `m_t == M_t` with `ρ_{t-1} < 1`, then `δ = 0`, contradicting `lb_{d_t}(ρ_{t-1}) > 0` (and a nonconstant polynomial cannot be constant on a non-degenerate interval).

### Exact `Fraction` Enumeration Results (All 61 Ordered Degree Sequences)
All ordered sequences from `{3, 5, 7, 9}` (plus `()` representing `d = 1` only) with total cost `<= B` were checked using exact `Fraction` arithmetic with outward rounding `rho_next_hi = ceil((1 - lb) / (1 + lb), 10^12)` and rational interior nodes (denominator `10^10`):
- **ML061-1 (`B=4`, 5 seqs):** `(3,3)` → `0.068620895247`, `(7,)` → `0.082569...`, `(5,)` → `0.154580...`, `(3,)` → `0.298744...`, `()` → `0.600000`.
- **ML061-2 (`B=4`, 5 seqs):** `(3,3)` → `0.182837715180`, `(7,)` → `0.210649...`, `(5,)` → `0.314389...`, `(3,)` → `0.478199...`, `()` → `0.739130`.
- **ML061-3 (`B=6`, 12 seqs):** `(5,5)` → `0.101296041762` (margin `+0.001296042` over `0.10`), `(3,3,3)` → `0.113345...`, `(3,7)` → `0.133702...`, `(7,3)` → `0.137890...`, all shorter sequences `>= 0.222794`.
- **ML062-1 (`B=5`, 8 seqs):** `(3,5)` → `0.035417429436`, `(5,3)` → `0.036801...`, `(9,)` → `0.080116...`, all shorter sequences `>= 0.111407`.
- **ML062-2 (`B=6`, 12 seqs):** `(5,5)` → `0.039417281136`, `(3,3,3)` → `0.047123...`, `(3,7)` → `0.057396...`, `(7,3)` → `0.060623...`, all shorter sequences `>= 0.117335`.
- **ML062-3 (`B=7`, 19 seqs):** `(3,3,5)` → `0.073470721703`, `(3,5,3)` → `0.075481...`, `(5,3,3)` → `0.076565...`, `(5,7)` → `0.091764...`, `(7,5)` → `0.093554...`, `(3,9)` → `0.1422...`, `(9,3)` → `0.1480...`, all shorter sequences `>= 0.10`.

---

## 4. Independent Multi-Start Direct Numerical Search

Completely independent of the Bellman decomposition, a multi-start Nelder-Mead optimizer (`seed = 20261229`) directly optimized all raw composed odd-polynomial coefficients `(c_{1,t}, c_{3,t}, ...)` using Remez seeds, perturbed seeds (`±5%, ±20%, ±50%`), sign-flipped intermediate seeds (negative intermediate intervals), and random starts (30 random starts on `ML061-3` `(5,5)`), evaluated on a combined 2,600-point uniform + Chebyshev grid.

| Case | `B` Sequences Tested (Best Fine-Grid Error) | Incumbent Sanity Check (`inc`) |
|---|---|---|
| **ML061-1** (`eps=0.05`) | `(3,3)`: `0.068621252`, `(7,)`: `0.082582495` | `(3,5)`: `0.017177690` (`<= 0.05`) |
| **ML061-2** (`eps=0.08`) | `(3,3)`: `0.182839192`, `(7,)`: `0.210686270` | `(3,5)`: `0.074187655` (`<= 0.08`) |
| **ML061-3** (`eps=0.10`) | `(5,5)`: `0.101311958`, `(3,3,3)`: `0.113347834`, `(3,7)`: `0.133706711`, `(7,3)`: `0.137905247` | `(3,3,5)`: `0.036343676` (`<= 0.10`) |
| **ML062-1** (`eps=0.02`) | `(3,5)`: `0.035420406`, `(5,3)`: `0.036801616`, `(9,)`: `0.080128303` | `(5,5)`: `0.006766350` (`<= 0.02`) |
| **ML062-2** (`eps=0.02`) | `(5,5)`: `0.039423776`, `(3,3,3)`: `0.047127912`, `(3,7)`: `0.057403129`, `(7,3)`: `0.060642759` | `(3,3,5)`: `0.009796077` (`<= 0.02`) |
| **ML062-3** (`eps=0.05`) | `(3,3,5)`: `0.073497848`, `(3,5,3)`: `0.075485251`, `(5,3,3)`: `0.076629376`, `(5,7)`: `0.091806645`, `(7,5)`: `0.093573675`, `(3,9)`: `0.142207583`, `(9,3)`: `0.148023626` | `(3,5,5)`: `0.019807399` (`<= 0.05`) |

Zero attempts beat `eps` at budget `B`; every incumbent budget sanity check easily beat `eps`.

---

## 5. Independent Exact Rational Bernstein Incumbent Verification

All 6 incumbent `.sbean` files from `open-algorithm-agents` `origin/main` were parsed via `sbean.py`, digest-checked against `metadata.json` and `cases.json`, cost-checked via `total_matmuls`, and verified over their **entire continuous domains** via exact `Fraction` Bernstein polynomial subdivision (completely independent of `CertifiedPolyApprox.lean`'s Taylor enclosure). For total degree `<= 45`, the exact fully expanded single polynomial was also verified via de Casteljau subdivision.

| Case | Submission / Candidate SHA-256 | Step Degrees (`D`) | Cost | `eps` | Stepwise Bernstein UB (Leaves) | Expanded Bernstein UB (`deg`, Leaves) | 401-pt Grid Sup | Prod Checker Cert Err (Ivs) |
|---|---|---|---:|---:|---:|---:|---:|---:|
| **ML061-1** | `ml061-v1-case1-opt-5`<br>`82eda9602436639251e567dc38a8535fe2be3bab0abbefc0b06eefc208dac72a` | `[3, 5]` (`15`) | 5 | 0.05 | `0.032169029` (4) | `0.032672636` (`15`, 2) | `0.017213316` | `0.049998780` (7) |
| **ML061-2** | `ml061-v1-case2-opt-5`<br>`56b61c4a39a64899a4e96eb046f02cf3772999493390dd727de022d4da5a7d3b` | `[3, 5]` (`15`) | 5 | 0.08 | `0.076360871` (13) | `0.076223008` (`15`, 9) | `0.074233250` | `0.079999710` (21) |
| **ML061-3** | `ml061-v1-case3-opt-7`<br>`b22b870dc020bc4be7470f8f8f9b644eb153170e2e7c1a83cd609c1e4b118e05` | `[3, 3, 5]` (`45`) | 7 | 0.10 | `0.096625360` (8) | `0.069290936` (`45`, 3) | `0.036427519` | `0.099998580` (15) |
| **ML062-1** | `ml062-v1-case1-opt-6`<br>`5fba5c19ca46025f035bb305acd6b021f6432289cfc11ad0f0b0b508fc2fb4bd` | `[3, 3, 3]` (`27`) | 6 | 0.02 | `0.018414929` (6) | `0.017916935` (`27`, 2) | `0.009415004` | `0.019999860` (12) |
| **ML062-2** | `ml062-v1-case2-opt-7`<br>`d7717258e3a7576c1aef51a1e9700c123f6d9a8a4f62a2b7268ddea6ffaba2ed` | `[3, 3, 5]` (`45`) | 7 | 0.02 | `0.019379215` (9) | `0.017763349` (`45`, 3) | `0.009865037` | `0.019999950` (19) |
| **ML062-3** | `ml062-v1-case3-opt-8`<br>`0fc11dc60f79cd349759d2c6bae43bd645caed74cd75b0fbc6de099758f432ed` | `[3, 3, 3, 3]` (`81`) | 8 | 0.05 | `0.045295709` (14) | Skipped (`D=81`) | `0.025037602` | `0.049999650` (27) |

All six incumbents verify with `0 <= empirical_lb <= bernstein_ub <= epsNum/epsDen` and exact `candidate_sha256` and `contract_sha256` matches.

---

## 6. Explicit Scope Limitations

These optimality claims apply **strictly** to the frozen `ML061 v1` / `ML062 v1` contract:
- Exact real/rational scalar sequential compositions `F = p_T ∘ ... ∘ p_1` with `oddOnly = true`, `maxDegree = 9`, and additive cost `sum_t (deg(p_t) + 1) / 2` (with cost `0` for `d = 1`).

They do **not** prove optimality over:
1. **Arbitrary matrix-polynomial DAGs / Paterson-Stockmeyer evaluation:** Under the frozen contract formula, `d = 9` costs `5` matmuls. In actual matrix evaluation, an odd degree-9 polynomial `X (c_1 I + c_3 A + B (c_5 I + c_7 A + c_9 B))` with `A = X^T X` and `B = A^2` executes in only **4** matrix multiplications (3 `n×n` + 1 `m×n`). On **ML061-1** (`[0.25, 1]`, `eps = 0.05`), the rational degree-9 polynomial
   `step(0, 50213, 0, -223348, 0, 532249, 0, -569240, 0, 220576)` at `scale = 10000`
   achieves exact expanded Bernstein error `<= 0.048252720 <= 0.05` (Remez optimal `~0.045074`, `CertifiedPolyApproxChecker` `cert_err = 0.04999993`, `contract_cost = 5`, 7 Bernstein leaves). On `ML061-2` (`eps=0.08`) and `ML062-1` (`eps=0.02`), single `d = 9` achieves `~0.14327` and `~0.08012`, so neither meets `eps` even under Paterson-Stockmeyer.
2. **Floating-point (BF16/FP16/FP32) implementations:** Exact rational arithmetic ignores rounding, overflow, and cancellation (which is notably harsher for unfactored high-degree polynomials like `d = 9` with `|c_7| ≈ 56.9` than for composed `(3, 5)` schedules).
3. **Non-odd or rational / non-polynomial orthogonalization algorithms:** e.g., even-degree polynomials, Padé/rational matrix iterations, QR, SVD, or Zolotarev rational functions (`polar express` / QDWH / Zolo-PD).
4. **Rectangular vs square matmul FLOP weighting:** The contract treats `X^T X`, `A^2`, and `X (...)` as equal unit matmuls.
