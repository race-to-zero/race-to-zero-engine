# Milestone 5 · ML Frontier Specification (`ML001`–`ML100`)

> **Core Scientific Mission:** Discover formally verified algorithmic improvements that directly cut the arithmetic, memory-IO, communication, and iteration costs of modern machine learning training and inference — verified in pure-core Lean `4.14.0` on CPU with zero Mathlib, zero `sorry`, zero `native_decide`, and standard axioms `{Classical.choice, Quot.sound, propext}` only.

---

## 1. Architecture & Registry Invariants

The ML Frontier roadmap (`challenges/ml_frontier/roadmap.json`, schema `rtz-ml-frontier-roadmap-v1`) registers **100 high-impact ML algorithm families (`ML001`–`ML100`)** alongside — and strictly without altering — the frozen `144`-family primary registry (`challenges/registry/problems.json`):

| Partition | ID Range | Total Families | Wave A (`open`) | `needs_new_verifier` | `research_draft` |
|---|---|---:|---:|---:|---:|
| **Priority A** — Matrix Multiplication & Linear Algebra | `ML001`–`ML015` | `15` | `6` | `4` | `5` |
| **Priority A** — Attention & KV Cache | `ML016`–`ML032` | `17` | `1` | `4` | `12` |
| **Priority A** — Quantization & Numerical Representations | `ML033`–`ML046` | `14` | `1` | `3` | `10` |
| **Priority A** — Training & Megakernels | `ML047`–`ML058` | `12` | `2` | `1` | `9` |
| **Priority A** — Optimizer Mathematics | `ML059`–`ML068` | `10` | `2` | `2` | `6` |
| **Priority B** — Recurrent & Alternative Sequence Models | `ML069`–`ML078` | `10` | `0` | `1` | `9` |
| **Priority B** — Distributed Training & MoE | `ML079`–`ML088` | `10` | `0` | `5` | `5` |
| **Priority B** — High-Impact LLM Inference | `ML089`–`ML100` | `12` | `0` | `7` | `5` |
| **Total** | **`ML001`–`ML100`** | **`100`** | **`12`** | **`27`** | **`61`** |

**Honest count separation:** Only the **12 Wave A** races (`36` executable cases) enter `challenges/open_races.json`. All `27` `needs_new_verifier` and `61` `research_draft` families (including `46` drafts where an existing verifier family already suffices once frozen instances and equivalence audits are completed, and `15` Wave C drafts awaiting certified-approximation or licence specifications) remain explicitly labeled as planned roadmap items and never inflate open competition counts.

---

## 2. Six Impact Areas

Every family maps to one primary impact area (and optional secondary areas) matching Race to Zero's public ML Frontier board:

1. **Faster matrix multiplication** (`faster_matrix_multiplication`) — exact bilinear tensor rank (`ML001`, `ML002`, `ML014`) and ternary/binary/INT4 shift-add linear circuits (`ML005`, `ML006`, `ML007`, `ML034`).
2. **Cheaper transformer training** (`cheaper_transformer_training`) — joint forward+backward linear-layer bilinear circuits (`ML014`), Cut Cross-Entropy forward+backward IO (`ML047`), Muon & Newton-Schulz matrix orthogonalization polynomials (`ML061`, `ML062`), and whole-block transformer fusion (`ML055`).
3. **Lower-cost LLM inference** (`lower_cost_llm_inference`) — ternary GEMV/GEMM (`ML005`, `ML006`), binary linear circuits (`ML007`), INT4 shift-add circuits (`ML034`), plus Wave B/C speculative decoding, KV caching, and continuous batching (`ML089`–`ML100`).
4. **More efficient attention** (`more_efficient_attention`) — FlashAttention-style tiled online-softmax SDPA forward IO (`ML016`), plus Wave B/C GQA, MLA, paged KV, and state-space sequence models (`ML017`–`ML032`, `ML069`–`ML078`).
5. **Better numerical representations** (`better_numerical_representations`) — INT4 (`ML034`), ternary (`ML005`, `ML006`), binary (`ML007`), certified polynomial approximations (`ML061`, `ML062`), plus Wave B/C MXFP4/NVFP4/FP8 packing and error-bounded accumulation (`ML033`–`ML046`).
6. **More efficient GPU memory use** (`more_efficient_gpu_memory_use`) — whole-transformer-block forward+backward fusion (`ML055`), tiled SDPA IO (`ML016`), and chunked Cut Cross-Entropy (`ML047`).

---

## 3. Verifier Families & `.sbean` v2 Profiles

Wave A spans **four pure-core Lean `4.14.0` verifier families** (three newly introduced in Milestone 5 plus existing `MemorySchedule`):

| Verifier Family | `.sbean` `alg_block` | Pure-Core Lean `4.14.0` Soundness Theorem | Primary Cost Metric | Secondary Guardrails (Anti-Cost-Shifting) |
|---|---|---|---|---|
| **`BilinearTensor`** | `bilin_tensor` | `RaceToZero.Families.BilinearTensor.checkBilinearTensor_sound` | Bilinear rank `R = len(terms)` (`<= max_rank`) | Bounded `add_ops <= max_add_ops`, `\|coeff\| <= max_coeff_abs`, `1 <= denom <= max_denom` |
| **`QuantizedLinear`** | `quant_linear` | `RaceToZero.Families.QuantizedLinear.checkQuantLinearDAG_sound` | Exact shift-add ops (`add`/`sub`/`shl`/`neg`, `<= max_ops`) | Bounded `circuit_depth <= max_depth`, per-node `L1 norm <= max_l1_norm`, `0 <= shift <= max_shift` |
| **`CertifiedPolyApprox`** | `poly_approx` | `RaceToZero.Families.CertifiedPolyApprox.checkPolyApproxSchedule_sound` | Exact matmul cost `sum_t step_matmuls(p_t, odd_only)` (`<= max_matmuls`) | Universal `forall s in [a,b], \|F(s) - g(s)\| <= eps_num / eps_den`, `odd_only`, `max_steps`, `max_degree`, `max_coeff_abs` |
| **`MemorySchedule`** | `memsched` | `RaceToZero.Families.MemorySchedule.checkMemSchedule_sound` | Modeled HBM load/store + rematerialization cost | Hard SRAM `capacity`, strict topological dependencies, `max_instrs <= 512`, mandatory output stores |

---

## 4. Twelve Wave A Live Packages (`36` Cases)

All 12 Wave A packages are generated deterministically by [`tools/ml_frontier_generator.py`](../tools/ml_frontier_generator.py) with canonical SHA-256 `generator_digest` provenance, honest `contract_classification` and `executable_scope_note`, strong realistic baselines (`baseline.sbean`), strictly better shipped references (`reference.sbean`, `0` pts), adversarial negative tests (`tests/invalid_case1.sbean`), and verified `< 8s` Lean `4.14.0` replay under `8 GiB` `RLIMIT_AS`:

| Race ID | Verifier Family | Contract Scope | Cases (Executable Shapes) | Baseline -> Reference |
|---|---|---|---|---|
| **`ML001`** | `BilinearTensor` | `mathematical_subproblem` | Dense GEMM `<2,2,2>`, `<2,3,3>`, `<3,3,3>` | `8/18/27` -> `7/15/23` (Strassen / Hopcroft-Kerr / Laderman) |
| **`ML002`** | `BilinearTensor` | `mathematical_subproblem` | Rectangular GEMM `<2,3,2>`, `<2,2,4>`, `<2,4,4>` | `12/16/32` -> `11/14/28` (Block-Strassen / rectangular rank) |
| **`ML005`** | `QuantizedLinear` | `mathematical_subproblem` | Ternary GEMV (`16x16` random, `32x32` structured, `64x64` sparse block-ternary) | `121/261/237` -> `87/158/185` (direct add/sub -> bounded pair-CSE) |
| **`ML006`** | `QuantizedLinear` | `mathematical_subproblem` | Fused multi-head ternary GEMM (`32x16`, `48x24`, `64x32`) | Direct per-row -> bounded cross-head shared-CSE reference |
| **`ML007`** | `QuantizedLinear` | `mathematical_subproblem` | Binary-weight (`{-1,+1}`) matmul (`16x16` dense; `32x32` / `48x48` on frozen structured supports, 9 / 7 weights per row) | `240/256/288` -> `128/177/209` (direct -> 2-col Mailman / bounded CSE) |
| **`ML014`** | `BilinearTensor` | `mathematical_subproblem` | Joint fwd+bwd linear layer `(Y=XW, dX, dW)` (`2x2x2`, `2x3x2`, `2x3x3`) | `24/36/54` -> `21/33/45` (3x independent -> coupled bilinear frontier) |
| **`ML016`** | `MemorySchedule` | `scheduling_abstraction` | Tiled SDPA forward online-softmax DAG (`39`, `50`, `61` nodes) | Materialized `S`/`P` HBM -> FlashAttention-style tiled SRAM |
| **`ML034`** | `QuantizedLinear` | `mathematical_subproblem` | Signed INT4 (`[-8..7]`) linear circuits (`12x12`, `16x16`, `24x24`) | Direct per-entry CSD -> joint bit-plane shift-add CSE |
| **`ML047`** | `MemorySchedule` | `scheduling_abstraction` | Cut Cross-Entropy fwd+bwd chunked DAG (`40`, `52`, `58` nodes) | Materialized logits -> chunked SRAM recomputation |
| **`ML055`** | `MemorySchedule` | `scheduling_abstraction` | Full transformer block fwd+bwd fusion DAG (`48`, `56`, `62` nodes) | Unfused eager layer checkpoints -> fused SRAM + selective remat |
| **`ML061`** | `CertifiedPolyApprox` | `mathematical_subproblem` | Muon orthogonalization odd polynomial schedules on `[sigma_min, 1]` | Cubic Newton-Schulz -> quintic Muon certified schedule |
| **`ML062`** | `CertifiedPolyApprox` | `mathematical_subproblem` | Newton-Schulz odd polynomial discovery under tight spectral intervals | Stationary cubic NS -> non-stationary quintic/cubic schedule |

*(Note on `QuantizedLinear` sizing: dense `32x32` / `48x48` binary matrices need `> 280` ops with `32+` nonzeros per row and exceed the measured `< 8s` pure-core Lean replay envelope, so those Wave A cases use frozen structured supports; all `72` baseline/reference replays measured `<= 7.8s` under `8 GiB` `RLIMIT_AS`.)*

*(Note on literature optima: `ML001-1` (`<2,2,2>`, rank `7`, Winograd 1971) and `ML002-1` (`<2,3,2>` ≅ `<2,2,3>`, rank `11`, Alekseyev 1985) ship references that already meet published lower bounds — they are calibration cases with no expected headroom and carry `literature_note.recommended_bot_eligible: false`. These are not Lean-verified, so they are not labeled `PROVEN_OPTIMAL`. `ML001-3` (`<3,3,3>`) stays open between Bläser's lower bound `19` and Laderman's `23`.)*

*(Note on `MemorySchedule` node envelopes: pure-core Lean `4.14.0` kernel reduction for `checkMemSchedule` executes in `2.5s–3.6s` under `8 GiB` `RLIMIT_AS` up to `62` nodes / `~212` instructions, whereas `>= 74` nodes exceeds the `8s` CI budget; executable `cases.json` node counts (`39/50/61`, `40/52/58`, `48/56/62`) are the single source of truth and remain genuinely larger and structurally distinct from `A01` and `F03`, with zero equivalence duplicates.)*

---

## 5. Discovery Levels, Difficulty Tiers & Safety Guardrails

- **Difficulty Tiers:** `Tier 1` (entry discovery) through `Tier 5` (deep coupled research) and `Frontier` (open mathematical conjectures such as `<3,3,3>` rank `19..23` over $\mathbb{Z}$ and tight-interval Muon/Newton-Schulz schedules).
- **Discovery Levels (`A`–`D`):**
  - `A`: Single frozen finite instance verified universally over all inputs in Lean `4.14.0`.
  - `B`: Multi-instance family / held-out confirmation suite generalization.
  - `C`: Parametric theorem or recurrence verified for unbounded sizes.
  - `D`: Composed multi-objective or cross-layer algorithmic breakthrough with formal lower-bound / optimality certification.
- **Maintainer-Only Activation Guard:** `tools/ml_frontier_generator.py` NEVER auto-activates untrusted proposals into `challenges/open_races.json`. Staging/generation requires explicit maintainer invocation, full Lean `4.14.0` replay (`< 8s` per case), adversarial negative rejection, `0` equivalence duplicates (`tools/equivalence_audit.py`), and 14-point linter clearance (`tools/challenge_linter.py`).
- **Disabled Tracks Remain Off:** Official GPU benchmarking (`disabled_by_policy`), autonomous production optimizer promotion (`disabled_by_policy`), and competitive RSI@home intake (`disabled`) remain strictly off. Scheduling abstractions (`ML016`, `ML047`, `ML055`) model discrete HBM IO and rematerialization only — never floating-point kernel correctness or hardware wall-clock timing.
