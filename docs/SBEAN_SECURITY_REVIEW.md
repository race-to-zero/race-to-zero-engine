# Race to Zero · Safe Bean (`.sbean` v1) & Decentralised Verification Security Review

**Scope:** Independent security audit of `checkers/bean/sbean.py`, `checkers/pipeline.py`, `checkers/semantic.py`, `challenges/contracts/races.json`, `challenges/corpus/sbean/`, and the decentralised worker / federated benchmarking threat boundaries.
**Pinned Upstream:** `bean-lang==0.5.3` (`Chokyotager/Bean` commit `5460ec9e0fa2b2b91e6f12a751043a94eefbe0a7`, tag `v0.5.3`, MIT, `dependencies = []`), Lean `4.14.0` (authoritative local task checkers), Lean `v4.36.0` (upstream Bean `strict_v1`), OpenSSL `3.6.5` (`Ed25519` + NIST FIPS 204 `ML-DSA-65`).

---

## 1. Executive Summary & Expressiveness-vs-Authority Principle

Race to Zero follows a sharp separation aligned with Richard Sutton's Bitter Lesson: **maximize mathematical expressiveness while minimizing execution authority.**

- **Allowed (high mathematical freedom):** Arithmetic reformulation, common subexpression elimination (CSE), algebraic factorisation, sparsity/masking, tiling/fusion, and parallel recurrence scans expressed as pure, bounded dataflow (`#@kind bean`) or hook-free `gbean_v2` operator capsules (`#@kind cbean`).
- **Denied (zero execution authority):** Oracles, unproven `assume` clauses, external/FFI/C++ nodes (`extern`, `MegaExternNode`), host preparation hooks (`prepare_hook`, `custom_inits`, `init_kind='custom'`), arbitrary imports/`#include`, filesystem traversal (`..`), URIs (`file://`, `http://`, `https://`), inline assembly/PTX (`__asm__`, `asm`, `__global__`, `__device__`, `ptx`), compiler/verifier bypass flags (`--allow-`, `--no-verify`, `-Xptxas`), non-finite constants (`NaN`, `Infinity`), duplicate JSON keys, unbounded loops, and raw `.bean`/`.cbean`/`.gbean`/`.lean`/`.olean`/`.cu`/binary uploads.
- **Core invariant:** Passing `.sbean` v1 validation or compiling cleanly with `bean-lang==0.5.3` **never** proves mathematical equivalence, cost optimality, or GPU safety (`proof_verified=False`, `compilation_is_proof=False`).

---

## 2. Positive Allowlist Audit (`checkers/bean/sbean.py`)

### 2.1 `#@kind bean` Positive AST Allowlist

Audited directly against `bean-lang==0.5.3` (`bean_ast`, 40 total classes):

| Partition | Count | Classes | Policy |
|---|---|---|---|
| **Allowlisted AST dataclasses** (`ALLOWED_BEAN_AST_NODES`) | **28** | `BeanProgram`, `Param`, `ParStmt`, `ForStmt`, `IfStmt`, `LetStmt`, `LetExpr`, `StoreStmt`, `BinOp`, `UnaryOp`, `VarRef`, `NumLit`, `IndexExpr`, `SliceRange`, `TupleExpr`, `MaskExpr`, `ClampExpr`, `SafeIdxExpr`, `GatherExpr`, `PermuteExpr`, `TileFoldExpr`, `ContractExpr`, `ContractSp24Expr`, `OuterExpr`, `BlockScaleExpr`, `BitOpExpr`, `PopOpExpr`, `ScanFoldExpr` | Permitted subject to `bean_typecheck.typecheck_program()`, AST depth/node caps, and `analyze_sbean_resources()`. |
| **Explicitly rejected AST nodes** (`EXPLICITLY_REJECTED_BEAN_AST_NODES`) | **5** | `OracleDecl`, `OracleCallExpr`, `AssumeClause`, `RandExpr`, `AbsentExpr` | Hard-rejected in `_walk_bean_ast()` and via static text scan. |
| **Unlisted AST nodes** (fail-closed default deny) | **2** | `SortExpr`, `WhileTileStmt` | Rejected by positive allowlist (`cls_name not in ALLOWED_BEAN_AST_NODES`) — prevents unbounded while-tile loops or unreviewed sort primitives until separately audited. |
| **Base / parser infrastructure** (non-dataclass) | **5** | `Expr`, `Stmt`, `Token`, `BeanParser`, `BeanCompileError` | Not AST payload nodes. |

**Audit verdict:** Every dataclass node produced by `bean_ast.parse_bean_source()` is checked recursively by `_walk_bean_ast()` against `ALLOWED_BEAN_AST_NODES` (default-deny). Any future AST node added in a newer `bean-lang` release is automatically rejected until explicitly reviewed and allowlisted.

### 2.2 `#@kind cbean` Positive JSON & Capsule Allowlist

`_validate_capsule_allowlist()` enforces 11 explicit positive key allowlists across every nested JSON object inside `capsule_json <<EOF ... EOF`:

- `_CBEAN_TOP_KEYS`, `_CBEAN_IO_SIG_KEYS`, `_CBEAN_PARAM_KEYS`, `_CBEAN_STATE_KEYS`, `_CBEAN_MUT_STATE_KEYS`, `_CBEAN_DAG_KEYS`, `_CBEAN_INTERMEDIATE_KEYS`, `_CBEAN_STAGE_KEYS`, `_CBEAN_CONTROL_KEYS` (`_CBEAN_ALLOWED_CONTROL_KINDS = {"noop", "seq", "if", "while", "smem"}`), `_CBEAN_CUTE_LAYOUT_KEYS`, and `_CBEAN_ALLOWED_METADATA_KEYS` (`{"description", "author_note", "target_race", "is_parser_fixture"}`).
- Duplicate keys and non-finite constants (`NaN`, `Infinity`) are rejected at parse time via `object_pairs_hook` and `parse_constant`.
- Every stage in `fwd_dag` and `bwd_dag` must have `kind == "gbean_v2"`, `extern_kind is None`, `extern_desc == {}`, `fallback_bean_spec is None`, `schedule_ir is None`, and non-empty safe `gbean_v2_text`.
- `_check_dag_acyclic()` verifies topological acyclicity across both dataflow producer/consumer edges and `explicit_edges`.
- **Authoritative backward obligation:** `_validate_cbean_kind()` reads `challenges.contracts.get_race_contract(race)["requires_backward"]` directly (zero hardcoded race list in `sbean.py`), enforcing a non-empty `bwd_dag` across all **35** training families in `challenges/contracts/races.json` (including `A01`, `M02`, `F01`, `C08`, etc.).

**Audit note on `control.kind == "while"`:** `_CBEAN_ALLOWED_CONTROL_KINDS` currently permits `"while"` in `cbean` stage control blocks (`max_iters` bounded). Reviewers promoting any `cbean` race to open intake must ensure `max_iters` is checked strictly as a bounded positive integer in both static resource analysis and the race semantic checker.

---

## 3. Resource-Bound Model (`analyze_sbean_resources`)

`analyze_sbean_resources()` runs on **both** `bean-lang` AST walks and pure-stdlib fallback regex scans to stop compute-bomb and memory-exhaustion payloads before compilation or Lean replay:

| Bound | Default Ceiling | M03 Override | Attack Mitigated |
|---|---|---|---|
| UTF-8 bytes / lines | `32,768` bytes / `400` lines | Same | Parser DoS, oversized issue payload |
| Delimiter / JSON / AST depth | `16` | Same | Stack exhaustion / `RecursionError` |
| AST dataclass nodes | `2,048` | Same | Exponential AST / elaborator blowup |
| Loop nesting depth | `4` | Same | Deeply nested compute bombs |
| Loop trip product | `65,536` | `1,024` | Small-source compute bombs (e.g., `m03_compute_bomb.sbean`: `1024^3` iterations rejected) |
| Expanded ops | `1,000,000` | `8,192` | Verification / codegen timeout |
| Declared tensor elements | `67,108,864` | `8,192` | Buffer OOM |
| Intermediate bytes | `256 MiB` | Contract cap | Scratchpad / SRAM / host OOM |
| Emitted code bytes | `256 KiB` | Contract cap | Code-size / compile-time blowup |
| Capsule stages (`fwd + bwd`) | `16` | Same | Multi-stage lowering explosion |

**Fail-closed symbolic bounds:** Any loop upper bound or tensor dimension using an unknown symbolic identifier not present in `limits["symbolic_dim_bounds"]` (or contract `cases` shapes for `cbean` `io_sig` tensors) fails closed with a violation.

**Residual limitation:** Static loop-trip multiplication is a sound conservative heuristic for structured `for`/`par`/`tile_fold`/`scan_fold` loops, not a general termination or exact runtime complexity proof. Wall-clock timeouts and OS/container cgroup limits remain mandatory defense-in-depth.

---

## 4. Process & Container Isolation (`verify_sbean_strict`)

`verify_sbean_strict()` isolates pinned `bean_verify_strict` execution when `bean-lang==0.5.3`, `beanc`, `elan` toolchain `leanprover/lean4:v4.36.0`, and the pinned Bean `lean/` workspace are all present (failing closed with `status="unavailable"` if any precondition is missing):

- **Implemented process controls:**
  - Invokes `[sys.executable, "-I", "-c", _ISOLATED_WORKER_CODE, str(req_path)]` (`-I` isolates from user site-packages and `PYTHONPATH`).
  - Fresh `tempfile.TemporaryDirectory()` working directory; `shell=False`; wall-clock `subprocess.run(..., timeout=timeout_s)`.
  - Scrubbed environment containing only `PATH`, `HOME`, `ELAN_HOME`, `ELAN_TOOLCHAIN`, `BEAN_LEAN_DIR`, `TMPDIR` (strips GitHub tokens, API keys, cloud credentials).
  - POSIX `RLIMIT_CPU` and `RLIMIT_FSIZE` (64 MiB) applied via `preexec_fn`.
  - Verifies exit code `0`, canonical `sbean_sha256` echo match, and core axiom allowlist (`{"propext", "Classical.choice", "Quot.sound"}`, explicitly forbidding `sorryAx`).
- **Honest OS-level rlimit finding (critical for production workers):**
  - On Linux, `RLIMIT_NPROC` is per-UID across all host processes and **`RLIMIT_AS` / `RLIMIT_DATA` break Lean 4 worker thread spawning** because Lean 4 reserves multi-GB virtual address arenas upfront (causing spurious `EAGAIN` / allocation failures even on tiny proofs).
  - Furthermore, `subprocess.run` alone does **not** drop network namespaces, isolate the filesystem (`HOME` is still readable for `elan`), or prevent fork-bombing within the UID.
  - **Production requirement:** Untrusted multi-tenant or automated strict verification workers MUST run inside **disposable, network-free Linux containers or microVMs** enforcing memory (`memory.max`), PID (`pids.max`), CPU quota, and read-only mounts of `elan` + pinned Bean `lean/` via **cgroups v2 + namespaces**, with zero host secrets or sockets mounted.

---

## 5. Semantic Verification, 10-Dimension Pipeline & Upstream `bean-lang==0.5.3` Bug

### 5.1 10-Dimension Separation (`checkers/pipeline.py` & `checkers/semantic.py`)

`checkers/pipeline.py` tracks **10 strictly independent dimensions** bound to the same `(canonical_sbean_sha256, spec_sha256, race_id, spec_version)`:

1. `format_and_syntax`
2. `structural_safety`
3. `resource_boundedness`
4. `mathematical_correctness`
5. `gradient_correctness`
6. `numerical_correctness`
7. `computational_cost_correctness`
8. `compiler_and_lowering_correctness`
9. `empirical_performance`
10. `independent_reproduction`

Key security properties verified in audit:
- `eligible_for_record` is `True` **only** when format, safety, resources, mathematical correctness, cost correctness, and applicable gradient/numerical checks pass/prove AND `derived_cost < incumbent_cost` strictly.
- `checkers/semantic.py` returns `status="unimplemented"` (never silently passing) for any family lacking a proved semantic checker.
- `m03_wrong_math_valid_sbean.sbean` passes static `.sbean` checks yet **fails** `mathematical_correctness` via pinned Lean `4.14.0` replay (`RaceToZero.M03.checkM03_sound`).
- `a01_parser_fixture_copy.sbean` passes static `.sbean` checks yet **fails** `mathematical_correctness` on A01 causal SDPA semantics (copy-only `gbean_v2` fixture does not satisfy `A01_UNPROVED_OBLIGATIONS`: exact softmax, online LSE stability, BF16/FP32 error bounds, causal masking, and `dQ`/`dK`/`dV` gradients).

### 5.2 Upstream `bean-lang==0.5.3` `cbean` Bug (`MegaHybridVerifyResult.tile_strict_v1_passed`)

Direct source inspection of installed `bean-lang==0.5.3` (`bean_cbean.verify_cbean_strict`, line 75) confirms an upstream defect:
```python
if verify_leaves_strict_v1 and not hv.tile_strict_v1_passed:
```
`hv` (returned by `bean_mega_verify.verify_mega_hybrid_strict`) is a `MegaHybridVerifyResult` instance that lacks the attribute `tile_strict_v1_passed`, raising `AttributeError`. `verify_cbean_strict` catches this exception into `errs` and returns `passed=False`, so **`verify_sbean_strict()` fails closed (`status="failed"`, `verified=False`) rather than silently succeeding**. Consequence: strict `cbean` leaf verification via upstream `bean_cbean.verify_cbean_strict(..., verify_leaves_strict_v1=True)` is blocked on `bean-lang==0.5.3` until fixed in a pinned upstream Bean release; never set `verify_leaves_strict_v1=False` to work around it.

---

## 6. Full Trusted Computing Base (TCB) & Assumptions

| TCB Component | Version / Pin | What We Trust It For | Mitigation / Disclosure |
|---|---|---|---|
| **Lean 4.14.0 kernel** | `leanprover/lean4:v4.14.0` | Soundness of pure core task-contract checkers (`RaceToZero.{N03,A01Tutorial,M03,A01Training}`) and `#print axioms` output. | Zero external imports; 39 theorems verified by `check_axioms.py`; core axioms only (`propext`, `Classical.choice`, `Quot.sound`); independent offline replay. |
| **Lean v4.36.0 + Bean `strict_v1`** | `leanprover/lean4:v4.36.0`, `bean-lang==0.5.3` (`5460ec9e...`) | Translation validation of lowered `.bean` programs (`verify_ml_strict` / `verify_alg_src_strict`); residual trust in Bean parser, elaborator, downstream CUDA/HIP/LLVM/`ptxas` compilers, hardware execution, and FP/reduction-order modeling. | Kept strictly separate from task-contract proof (`proof_verified=False` on translation alone); fails closed (`status="unavailable"`) whenever pinned workspace or Lean `v4.36.0` is absent. |
| **OpenSSL** | `3.6.5` (host; `>= 3.5` required for PQ) | `Ed25519` + NIST FIPS 204 `ML-DSA-65` (`hybrid-ed25519-ml-dsa-65`) signing and verification of receipts and C2SP checkpoints. | Fails closed if OpenSSL `< 3.5` attempts to verify `ML-DSA-65`; zero private keys in repo; public keys only under `transparency/keys/`. |
| **Python runtime & stdlib** | Python `3.11`–`3.14` | Strict JSON parsing, `.sbean` allowlist/resource checks, intake/scoring replay, RFC 6962 Merkle hashing. | Pure stdlib on critical paths; zero third-party PyPI installs in PR CI; `python3 -I` for isolated strict worker. |
| **GitHub Pages / Repo Admin** | `race-to-zero` org (`main` branch protection, `github-pages` env) | Canonical publication of reviewed snapshots and static site (`https://race-to-zero.github.io/`). | Manual `workflow_dispatch` deploy + Sigstore `actions/attest-build-provenance@4d101475...` (`v4.2.2`), C2SP checkpoints, external witnesses, and full offline git/snapshot mirror & reconstruction (`rtz reconstruct`). |

---

## 7. Decentralised Workers & Federated Benchmarking Threat Boundaries

1. **Untrusted task descriptions & peer messages (`DISCOVER` / `VERIFY`):** Pull-based workers fetching task briefs or public issue threads must treat all remote prose as untrusted data (`comms/` 14 software safeguards, ADR-008). Workers validate `spec_sha256` against pinned repository contracts before running discovery or verification, and never auto-fetch arbitrary URLs or execute contributed scripts.
2. **Asymmetric federation keys vs local HMAC placeholder:** The local stdlib HMAC-SHA256 implementation in `bench/manifest.py` is strictly a CPU test-harness placeholder and **MUST NEVER be used in federated or multi-operator benchmarking** (shared symmetric secrets would let any worker forge manifests or reports for another operator). Production federated manifests and benchmark reports MUST use **offline asymmetric keys (`hybrid-ed25519-ml-dsa-65` / `Ed25519` + Sigstore attestations)** where workers hold public verification keys only.
3. **No public self-hosted GPU runners:** Volunteer or project GPUs are NEVER attached as GitHub Actions `self-hosted` runners. Federated operators pull signed job manifests out-of-band onto dedicated, network-free, secret-free isolated hosts (one job per device, external daily/thermal/wall-time caps).
4. **Mandatory benchmark provenance disclaimer:** *"An authenticated benchmark report proves signature and payload integrity only — never independent proof that the measurement actually occurred."* Genuine empirical speedups require independent matching replication by a second operator on matching hardware.

---

## 8. Cross-Repo Contract Alignment Audit & Residual Risks

Audited during Wave 2A (`challenges/contracts/races.json` vs `checkers/bean/sbean.py` vs `race-to-zero.github.io`):

- **Aligned (`open-algorithm-agents`):** `challenges/contracts/races.json` defines 144 families with **35** `requires_backward: true` training races. `checkers/bean/sbean.py` contains zero hardcoded 35-race list and reads `challenges.contracts` directly (enforced automatically by `tests/test_security.py`).
- **Website drift flagged for Wave 2B remediation:**
  1. `race-to-zero.github.io/src/pages/races/[id]/agent.txt.ts:31` checks only `family.id === 'A01' || family.id === 'M02'` instead of all 35 `requires_backward` training families.
  2. `race-to-zero.github.io/src/pages/agent.txt.ts:74` states `"Training races (A01, M02)..."` instead of referencing all 35 training families from the authoritative contract.
  3. `race-to-zero.github.io/src/lib/sbean.ts` hardcodes `SBEAN_TRAINING_RACES` manually and does not yet mirror `sbean.py`'s positive `capsule_json` key allowlists or `analyze_sbean_resources()` checks.
- **Residual risks:** (1) Upstream `bean-lang` parser/elaborator bugs or `cbean` `verify_cbean_strict` `AttributeError`; (2) Linux host without cgroups v2 containerization running `verify_sbean_strict()` directly; (3) Downstream GPU compiler (`ptxas`/LLVM) or silicon errata outside formal proof scope; (4) Compromised operator hardware fabricating timings (mitigated by independent second-operator replication).

---

## 9. Level 2 Optimiser (`.sbean` v2 `#@kind opt` / RSI@home) Reward-Hacking Security Audit

Audited modules: `optimisers/obean.py`, `optimisers/evaluator.py`, `optimisers/benchmarks.py`, `optimisers/meta_evolve.py`, `optimisers/verify.py`.

| Boundary / Module | Controls Verified | Audit Observations & Residual Risks |
|---|---|---|
| **`.obean` v1 parser & AST evaluator (`optimisers/obean.py`)** | Mandatory 5-directive header (`#@obean version=1`, `#@kind obean`, `#@name`, `#@parent`, `#@capabilities eval_objective`); `16 KiB` / `256` lines / depth `12` caps; duplicate JSON key & `NaN`/`Infinity` rejection; `_FORBIDDEN_TEXT_RE` blocks `exec`, `eval`, `import`, `open`, `subprocess`, `socket`, `callback`, `hook`, `oracle`, `assume`, `extern`, `evaluator_source`, `hidden_optima`, `lambda`, `class`, `def`, `__import__`, `globals`, `locals`, URIs, `..`, `__`; `_validate_safe_expr` enforces strict arithmetic AST allowlist (max 160 chars, 32 AST nodes, zero `Attribute`/`Subscript`/`Lambda`/`Call` outside 8 clamped math funcs); `_eval_safe_expr` clamps `Pow` (`[-4, 4]`), `exp`, `log`, `sqrt`, and division by zero; bounded population (`<= 64`), islands (`<= 8`), and state budget (`<= 32 KiB`). | **Hardening note:** `_validate_safe_expr` checks function name membership and forbids keyword args, but does not statically check argument arity (e.g., `sin(1, 2)` raises `TypeError` at runtime rather than parse time; safely caught during runtime probe). Adding static arity checks would fail even earlier. |
| **Evaluator & hidden-optimum isolation (`optimisers/evaluator.py`, `optimisers/benchmarks.py`)** | All shift vectors, orthogonal rotation matrices, and hidden optima are captured strictly inside private `_evaluator` closures — never exposed in `BenchmarkTask` fields, `to_metadata_dict()`, or `spec_sha256`. Frozen `BenchmarkTask` metadata is snapshotted before and after every run (`_snapshot_task_guard`). Separate eval-count (`NAUC` under frozen `[f_baseline, f_target]`) vs wall-clock metrics. Malformed, out-of-bounds, and `NaN`/`Inf` proposals are rejected AND charged `>= 1` evaluation against `BudgetTracker`. | **Residual risk (in-process reflection):** Python closure isolation protects declarative `.obean` programs (which have zero Python code execution) cleanly. Any future untrusted native/Python optimiser plugin MUST run in a separate OS process communicating only via serialized `ask`/`tell` messages so it cannot inspect `task._evaluator.__closure__`. |
| **Bounded meta-evolution & verification (`optimisers/meta_evolve.py`, `optimisers/verify.py`)** | `MetaEvolveConfig` enforces hard ceilings (`max_generations <= 20`, `candidates_per_gen <= 32`, `wall_budget_s`, `max_memory_mb`). `stop_file` and `wall_budget_s` checked before every step. Separate frozen `dev` vs `fresh_confirmation` suites; promotion occurs in the **research archive only** when strictly beating incumbent on `fresh_confirmation` (`auto_deployed_to_production=False`, `modified_evaluator=False`, `modified_limits=False`). Append-only JSONL checkpoints + non-destructive `rollback_to_generation()`. `verify_optimiser_submission()` tracks 7 independent `verified_properties`, emits `EMPIRICAL_DISCLAIMER`, and has **zero collapsed `"verified": true` flag**. | **Residual risk:** Repeated reuse of the same `fresh_confirmation` seed across many meta-evolution campaigns can leak confirmation bits over time; operators must rotate fresh confirmation seeds periodically and never conflate optimiser `NAUC` with Level 1 formal work records or GPU speedups. |

---

## 10. Federated GPU Integrity, Calibration, Attestation & Funnel Security Audit

Audited modules: `bench/federation.py`, `bench/manifest.py`, `bench/calibration.py`, `bench/attestation.py`, `bench/funnel.py`.

- **Asymmetric federation & HMAC rejection:** `bench/federation.py` and `bench/manifest.py` (`verify_asymmetric_manifest`, `verify_federated_receipt`) unconditionally reject shared-secret HMAC schemes (`FORBIDDEN_FEDERATED_SCHEMES`) and require asymmetric public-key signatures (`Ed25519`, NIST FIPS 204 `ML-DSA-65`, or `hybrid-ed25519-ml-dsa-65`) via `transparency/signing.py`. Private keys are blocked recursively (`assert_no_private_keys_recursive`). `DEFAULT_DISPATCH_ENABLED = False`; zero public self-hosted GitHub Actions GPU runners.
- **Collusion, self-benchmarking, expiry & revocation:** `evaluate_performance_evidence()` and `assign_confirmation_operators()` exclude the submitting contributor (`contributor_user_id` / `contributor_org`) from independent replication credit, deduplicate multiple operators sharing the same `organisation_id` so same-org collusion cannot promote `T1` -> `T2`, enforce manifest expiry, and on key revocation fail closed in `verify_federated_receipt()` while preserving revoked receipts in `revoked_receipts` (`flags.revoked_evidence = True`) for full audit history.
- **Optional hardware/TEE attestation invariants (`bench/attestation.py`):** `AttestationReport.__post_init__` hard-enforces `bypasses_independent_replication is False` and forbids `elapsed_time_integrity=True` for `none_consumer_gpu`, `nvidia_cc_offline`, and `cpu_tee_offline`. `NullConsumerGPUProvider` keeps consumer GPUs first-class (`status="unavailable"`). Zero live NRAS/cloud calls.
- **Supplementary calibration & progressive funnel (`bench/calibration.py`, `bench/funnel.py`):** All 9 calibration workloads are tagged supplementary consistency evidence only (anomalies route to `needs_independent_reproduction_and_review`, never auto-rejecting genuine breakthroughs). `evaluate_funnel_progression()` withholds confirmation inputs until `is_frozen=True` and prerequisite stages pass, and `rank_and_allocate_replication()` reserves `exploration_budget_fraction` without starving unusual discoveries.

---

## 11. Pull-Based Worker Policy & Selector Security Audit

Audited modules: `worker/policy.py`, `worker/selector.py`.

- **Fail-closed local operator policy (`worker/policy.py`):** Rejects unknown keys, enforces `max_spend_usd == 0.0` default (`max_spend_usd > 0` rejected unless `allow_paid_backends=True` explicitly), enforces `1 <= max_active_tasks <= 30` (explicitly noting local-only single-device enforcement via `LOCAL_QUOTA_NOTICE`), checks pinned software versions without silent updates or installs, and supports local `stop_file` halting.
- **Untrusted prose isolation (`worker/selector.py`):** `build_task_index_from_snapshot()` excludes free-form prose fields (`task`, `required_result`, `summary`, `message`) from `rtz-task-index-v1` scheduling metadata so public descriptions cannot steer worker selection or inject commands. Note: `blockers` (capped 20 × 256 chars) and `work_unit` (capped 256 chars) are carried strictly as bounded display metadata and never evaluated by `score_task()`.

