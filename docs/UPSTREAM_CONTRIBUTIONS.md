# Upstream Contributions — Bean & CuBeans Integration Tracker

> **Governance notice:** This document tracks locally prepared upstream fixes and prioritised proposals for `Chokyotager/Bean` and `Chokyotager/CuBeans`. **No push, external issue, or pull request has been opened.** Production in Race to Zero remains strictly pinned to reviewed upstream releases (`bean-lang==0.5.3`, commit `5460ec9e0fa2b2b91e6f12a751043a94eefbe0a7`; `cubeans==0.1.0a1`, commit `99bbba880dfc271e740c230f0dfe268a6eadc125`, including PR #1 `4b9441b0`/`9dfd6bf2` and `dd25878a` PT-EMC replica-exchange sign fix). Cross-reference: [BEAN_REQUIREMENTS.md](BEAN_REQUIREMENTS.md) and [SBEAN_EXPRESSIVENESS_AUDIT.md](SBEAN_EXPRESSIVENESS_AUDIT.md).
>
> **Permanent principle:**
> *"Race to Zero must never inadvertently turn the limitations of its representation or verification machinery into assumptions about the limits of computation."*

## 1. Scope & Repository Responsibility Boundary

| Repository | Licence | Owns | Does NOT Own |
|---|---|---|---|
| `Chokyotager/Bean` (`main` @ `5460ec9`, tag `v0.5.3`) | MIT | Bean AST, parser, typechecker, `.cbean` / `.gbean` capsule compiler, `Bean.Verified` & `Bean.Verified.CBean` Lean 4 proofs, `verify_mega_hybrid_strict`, `verify_cbean_strict`, `verify_ml_strict`, `verify_alg_src_strict`, CUDA/Triton/CuTe/Pallas emitters | Race to Zero challenge contracts, GitHub intake, public leaderboards, federated GPU operator orchestration |
| `Chokyotager/CuBeans` (`main` @ `99bbba8`, updated `2026-12-28`) | MIT | *"Evolutionary optimiser for CUDA kernels"* — PT-EMC / evolutionary schedule search over CUDA kernels and Bean-generated candidates (PR #1 + `dd25878a` fixed replica-exchange log-ratio sign) | Formal proof soundness, Lean kernel verification, task contracts, trusted execution policy |
| `race-to-zero/race-to-zero-engine` (`repo_id: 1515109377`, formerly `open-algorithm-agents`) | Apache-2.0 | Race contracts, `.sbean` v1/v2 positive allowlist gate, independent Lean 4.14.0 task checkers, federated verification & transparency ledger, pinned upstream dependency versions | Upstream compiler internals (general compiler bugs/features belong upstream via reviewed PRs) |

**Upstream workflow policy:**
1. Work strictly in an isolated clone outside both Race to Zero repositories (e.g., `/home/hilbert/.cache/rtz-upstream-work/Bean`).
2. Reproduce every bug against upstream `main` before patching; record exact upstream SHA and check open issues/PRs first (verified `0` open issues and `0` open PRs on both `Chokyotager/Bean` and `Chokyotager/CuBeans` as of `2026-12-28`).
3. Keep fixes minimal, general-purpose, and soundness-preserving — never silence a failed proof, skip hybrid verification, or weaken `extern_assumed_abi` trust boundaries.
4. **Founder approval is mandatory before any `git push`, external issue, or PR.** Never auto-merge.
5. Never upgrade Race to Zero's pinned `bean-lang==0.5.3` or `checkers/bean/upstream_pins.json` until an upstream fix is merged, released/pinned, and **every affected Race to Zero challenge is revalidated** under pinned Lean.

---

## 2. Upstream Tracking Table

| Identified limitation | Affected challenges | Proposed solution | Responsible agent | Upstream branch | Pull request status | Review outcome | Integrated upstream revision |
|---|---|---|---|---|---|---|---|
| `verify_cbean_strict(..., verify_leaves_strict_v1=True)` crashes with `AttributeError: 'MegaHybridVerifyResult' object has no attribute 'tile_strict_v1_passed'` (`src/bean_cbean.py:1474`) | ~35+ training / multi-stage `.cbean` families incl. `A01`, `M02`, `F01`, `C08` | Add `tile_strict_v1_passed: bool = False` to `MegaHybridVerifyResult` (+ `to_dict()`) and compute it soundly inside `verify_mega_hybrid_strict(...)` from `verify_tiles_strict_v1`, `all_segments_passed`, and non-empty passing `per_tile_strict_v1` maps | Dedicated Upstream Integration Agent | `fix/cbean-strict-hybrid-attr` (local commit `e599c88` in `/home/hilbert/.cache/rtz-upstream-work/Bean`) | **Draft ready locally — NOT pushed / NOT opened** (awaiting founder approval) | Pending founder review | Not yet integrated (`main` @ `5460ec9` still affected) |
| `encode_bean_to_gbean_v2` casts exact `i32` `+`/`-`/`*` ops to `cast_f32` -> `add_f`/`sub_f`/`mul_f` -> `cast_i32` when `prefer_bank` is `None` (`src/bean_gbean_v2.py:4052–4057`, falling through to `:4166–4176`) | Exact-integer families using `.gbean` v2 (`M03`, integer/bitwise/indexing algorithms). Direct `bean_ast`/`bean_lower`/`bean_emit` CPU & Lean lowering are **NOT** affected. | Allow exact integer `+`/`-`/`*` in the `i` register bank (`add_i`, `sub_i`, `mul_i`) whenever both operands satisfy `_is_exact_int_operand`, `prefer_bank != "f"`, and operands are in the strict `i` bank (not float-coerced `idx`) | Stream D Agent | `fix/gbean-v2-preserve-int-dtype` (local commit `ef63e77` in `/home/hilbert/.cache/rtz-upstream-work/Bean`) | **Draft ready locally — NOT pushed / NOT opened** (awaiting founder approval) | Pending founder review | Not yet integrated (`main` @ `5460ec9` still affected) |
| PyPI wheel `bean-lang==0.5.3` omits the `lean/` Lake workspace (`LEAN_DIR` missing) | All 144 families using `strict_v1` | Package `lean/` source or document/publish a matched versioned Lean archive with SHA-256 manifest in release assets | Unassigned (tracked in `BEAN_REQUIREMENTS.md` #2) | Not started | Backlog | N/A | N/A |
| `verify_alg_src_strict` rejects `ParStmt` (`"Unsupported Alg stmt in strict_v1: ParStmt"`) | All `ParStmt` algorithmic kernels (currently routed to `verify_ml_strict` workaround) | Lower/verify bounded `ParStmt` inside `verify_alg_src_strict` or document `verify_ml_strict` as the canonical path with shared soundness theorem | Unassigned (`BEAN_REQUIREMENTS.md` #3) | Not started | Backlog | N/A | N/A |
| Constant-shape integer-literal `par`/`scan_fold` bounds rejected by `bean_ast` (`par row in 0..4096`) | Constant-shape / decode kernels (`M01`, `M03`, etc.) | Support bounded integer-literal `par` and `scan_fold` ranges in parser/typechecker with explicit expanded-work cap | Unassigned (`BEAN_REQUIREMENTS.md` #5) | Not started | Backlog | N/A | N/A |
| `WhileTileStmt` Lean termination bridge & `SortExpr` `Bean.Verified.ScanSort` bridge missing for strict checking | ~15–20 families (`O02`, top-k, radix sort, adaptive sparse skipping, iterative solvers) | Race to Zero Safe Bean v2 safely bounds `WhileTileStmt` (`max_iters` int cap + nesting/expanded-ops) and `SortExpr` (`N * ceil(log2(max(2, N)))` cost) statically; upstream should expose verified Lean termination lemmas for constant-`max_iters` `WhileTileStmt` and `Bean.Verified.ScanSort` refinement proofs for `SortExpr` | Unassigned (`BEAN_REQUIREMENTS.md` #9) | Not started | Backlog | N/A | N/A |
| Combinatorial schedule / permutation / comparator-network IR alignment missing from upstream `bean-lang==0.5.3` | `N03 v2`, `O02 v1`, `O01`, `O03`, `G02`, classical DAG families | Align Race to Zero's bounded `#@kind alg` declarative profile (`perm`, `schedule`, `network`, `dag`, `cert`, `partition_merge`) with upstream Bean grammar/IR as reviewed extensions so `.sbean` `#@kind alg` does not diverge into a competing general-purpose language | Unassigned | Not started | Proposal | N/A | N/A |
| `cubeans/runtime/native.py` hardcodes `"-std=c++17"` (ignores `CXXFLAGS`) | CuBeans PyTorch `2.16+` C++ `TORCH_LIBRARY` dispatcher (`sm_120` RTX 5070 verified `RuntimeWarning` fallback to Python `custom_op`) | Detect PyTorch >= `2.16` (or inspect header/compiler requirements) and emit `"-std=c++20"`, honoring `CXXFLAGS` when set | Unassigned (discovered during Lane A RTX 5070 probing) | Not started | Proposal | N/A | N/A |
| Lean 4 multi-GB virtual thread arenas trigger `EAGAIN` / `failed to create thread` under POSIX `RLIMIT_AS` (8 GiB), `RLIMIT_DATA` (4 GiB), `RLIMIT_NPROC` | All `strict_v1` deployments in sandboxed workers | Add upstream Lean invocation flag (`-j 1` / thread-count cap) and document tested cgroups/RSS/PID isolation profile | Unassigned (`BEAN_REQUIREMENTS.md` #6) | Not started | Backlog | N/A | N/A |
| Verified floating-point / BF16 / softmax / LSE error bounds missing beyond real-arithmetic stubs | ~60–80 ML families (`A01`–`A08`, `F01`–`F05`, `D01`–`D08`, `B01`–`B06`, `Q01`–`Q08`) | Formalised IEEE/BF16 rounding & error-bound theorems in `Bean.Verified` (enabling separate versioned approximate races) | Unassigned (`BEAN_REQUIREMENTS.md` #7) | Not started | Backlog | N/A | N/A |
| General sparse CSR/CSC/COO & cache-movement cost primitives missing | ~15–20 families (`N03`, sparse attention, graph algorithms) | Add typed sparse index/block-transfer primitives and verified memory-hierarchy cost accounting | Unassigned (`BEAN_REQUIREMENTS.md` #8) | Not started | Backlog | N/A | N/A |
| `SortExpr` / `ScanSort` & bounded `WhileTileStmt` termination bridge incomplete for strict checking | ~15–20 families (`O02`, top-k, radix sort, adaptive sparse skipping, iterative solvers) | Expose verified termination/cost lemmas for `SortExpr` and constant-`max_iters` `WhileTileStmt` | Unassigned (`BEAN_REQUIREMENTS.md` #9) | Not started | Backlog | N/A | N/A |
| Complex arithmetic / FFT primitives missing | ~6–10 families (spectral/FFT, RoPE/signal transforms) | Add native complex type or verified real/imag pair lowering + factorisation cost rules | Unassigned (`BEAN_REQUIREMENTS.md` #10) | Not started | Backlog | N/A | N/A |
| Declarative zero-code data transforms & strict `ScheduleIR` schema missing (hosts rely on opaque `prepare_hook` / `custom_inits`) | All schedule & training families (`M01`, `M02`, `A01`) | Define side-effect-free declarative transform IR charged honestly to modelled work/memory cost | Unassigned (`BEAN_REQUIREMENTS.md` #11) | Not started | Backlog | N/A | N/A |
| Stateful bounded ask/tell controller profile missing for `.obean` meta-optimisers | Cross-cutting (all 144 families) | Specify bounded stateful `.obean` v1 profile without requiring external Python expression AST interpreters | Unassigned (`BEAN_REQUIREMENTS.md` #12) | Not started | Backlog | N/A | N/A |
| `Chokyotager/CuBeans` requires GPU/CUDA environment for discovery-time import (no CPU-only PT-EMC probe/package) | All 144 families during CPU-only reproducible optimiser comparisons | Optional CPU-only packaging extra exposing PT-EMC + MAP-Elites search interface without mandatory `torch`/`cuda` import | Unassigned (`BEAN_REQUIREMENTS.md` #13) | Not started | Backlog | N/A | N/A |
| Stable `strict_v1` certificate receipt binding & content-addressed sub-DAG/lemma reuse | Cross-cutting (all 144 families; large multi-stage capsules like `M03-3` 64×128) | Standardise JSON receipt (canonical input SHA-256, Bean commit, Lean toolchain, axiom list) and hash-addressed sub-DAG lemma cache | Unassigned (`BEAN_REQUIREMENTS.md` #14–#15) | Not started | Backlog | N/A | N/A |

---

## 3. Review-Ready PR Draft — `Chokyotager/Bean` (`fix/cbean-strict-hybrid-attr`)

- **Target repository:** `Chokyotager/Bean`
- **Base branch / commit:** `main` @ `5460ec9e0fa2b2b91e6f12a751043a94eefbe0a7` (`v0.5.3`)
- **Local feature branch:** `fix/cbean-strict-hybrid-attr` @ `e599c88a7aed0ca7f4c9e008090788d3c0d7f7e1`
- **Local working copy:** `/home/hilbert/.cache/rtz-upstream-work/Bean` (isolated outside Race to Zero repos; **not pushed**)
- **Proposed PR Title:** `fix(cbean): expose tile_strict_v1_passed on MegaHybridVerifyResult`

### Summary & Engineering Justification

Calling `bean_cbean.verify_cbean_strict(..., verify_hybrid_plan=True, verify_leaves_strict_v1=True)` crashes in both `fwd` and `bwd` verification paths because `src/bean_cbean.py:1474` checks `hv.tile_strict_v1_passed`, while `MegaHybridVerifyResult` (`src/bean_mega_verify.py:5021`) does not define that field.

Instead, `verify_mega_hybrid_strict(...)` already computes and stores per-segment leaf `strict_v1` outcomes under `segment_results[sid]["per_tile_strict_v1"]` and `segment_results[sid]["passed"]`. Because `verify_cbean_strict` catches `Exception`, the `AttributeError` silently degrades valid capsules to `passed=False`, `cert_tier="cbean_static_only"`, `hybrid_arena_verified=False`, and `leaves_strict_v1_verified=False`.

This patch adds `tile_strict_v1_passed: bool = False` directly to `MegaHybridVerifyResult` (and its `to_dict()` output) and computes it strictly and soundly in `verify_mega_hybrid_strict(...)`:

```python
tile_strict_v1_passed = bool(
    verify_tiles_strict_v1
    and all_segments_passed
    and bool(segment_results)
    and all(
        isinstance(seg, dict)
        and seg.get("passed") is True
        and isinstance(seg.get("per_tile_strict_v1"), dict)
        and bool(seg["per_tile_strict_v1"])
        and all(ok is True for ok in seg["per_tile_strict_v1"].values())
        for seg in segment_results.values()
    )
)
```

### Minimal Reproducible Example

Using Race to Zero's `SAMPLE_SBEAN_CBEAN` fixture (stripped of `#@` header lines) against the pinned Lean `v4.36.0` workspace:

```bash
BEAN_LEAN_DIR=/home/hilbert/.cache/rtz-bean-lean/5460ec9e0fa2b2b91e6f12a751043a94eefbe0a7/lean \
PYTHONPATH=/home/hilbert/.cache/rtz-upstream-work/Bean/src:/data/RaceToZero/repos/open-algorithm-agents \
/home/hilbert/miniconda3/envs/racetozero/bin/python3 -c "
import bean_cbean
from checkers.bean.sbean import SAMPLE_SBEAN_CBEAN
body = '\n'.join(ln for ln in SAMPLE_SBEAN_CBEAN.splitlines() if not ln.startswith('#@'))
cap = bean_cbean.parse_cbean_text(body)
rep = bean_cbean.verify_cbean_strict(
    cap, {'B': 4, 'D': 8},
    verify_lean=True, verify_hybrid_plan=True, verify_leaves_strict_v1=True
)
print('PASSED:', rep.passed)
print('TIER:', rep.cert_tier)
print('LEAN_OK:', rep.lean_verified)
print('HYBRID_OK:', rep.hybrid_arena_verified)
print('LEAVES_OK:', rep.leaves_strict_v1_verified)
print('ERRORS:', rep.errors)
"
```

**Before patch (`main` @ `5460ec9`):**
```text
PASSED: False
TIER: cbean_static_only
LEAN_OK: True
HYBRID_OK: False
LEAVES_OK: False
ERRORS: ("[fwd hybrid] 'MegaHybridVerifyResult' object has no attribute 'tile_strict_v1_passed'", "[bwd hybrid] 'MegaHybridVerifyResult' object has no attribute 'tile_strict_v1_passed'")
```

**After patch (`fix/cbean-strict-hybrid-attr` @ `e599c88`):**
```text
PASSED: True
TIER: cbean_full_strict_v1
LEAN_OK: True
HYBRID_OK: True
LEAVES_OK: True
ERRORS: ()
```

### Executed Regression Test Output (Step 1C Verification, Detached Worktree at `e599c88`)

Executed with Conda Python `3.14.11` (`/home/hilbert/miniconda3/envs/racetozero/bin/python3`) against `e599c88` in a temporary detached `git worktree` (installed `bean-lang==0.5.3` in Conda untouched; main clone remained on `fix/gbean-v2-preserve-int-dtype` @ `ef63e77`):

```text
ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 \
BEAN_LEAN_DIR=/home/hilbert/.cache/rtz-bean-lean/5460ec9e0fa2b2b91e6f12a751043a94eefbe0a7/lean \
PYTHONPATH="$WT/src" \
/home/hilbert/miniconda3/envs/racetozero/bin/python3 -m unittest tests/test_v05_cbean_capsule.py -v

...
test_12_hybrid_result_tile_strict_v1_passed_contract ... ok
test_4_lean_cbean_soundness_and_adversarial_rejections ... [CBean Lean] positive capsule check: tier=cbean_envelope_lean_v1+extern_assumed_abi, lean=0.198s PASS
ok
...
Ran 12 tests in 5.390s
OK
```

Live `SAMPLE_SBEAN_CBEAN` check on `e599c88` (`verify_lean=True, verify_hybrid_plan=True, verify_leaves_strict_v1=True`):
```text
PASSED: True
TIER: cbean_full_strict_v1
LEAN_OK: True
HYBRID_OK: True
LEAVES_OK: True
EXTERN_NODES: ()
ERRORS: ()
```

### Exact Unified Diff (`git show e599c88`)

```diff
diff --git a/src/bean_mega_verify.py b/src/bean_mega_verify.py
index 5714c49..90226a2 100644
--- a/src/bean_mega_verify.py
+++ b/src/bean_mega_verify.py
@@ -5031,6 +5031,7 @@ class MegaHybridVerifyResult:
     reference_equiv_checked: bool
     errors: Tuple[str, ...]
     warnings: Tuple[str, ...]
+    tile_strict_v1_passed: bool = False
 
     def to_dict(self) -> Dict[str, Any]:
         return {
@@ -5042,6 +5043,7 @@ class MegaHybridVerifyResult:
             "alignment_256b_ok": self.alignment_256b_ok,
             "acyclicity_ok": self.acyclicity_ok,
             "reference_equiv_checked": self.reference_equiv_checked,
+            "tile_strict_v1_passed": self.tile_strict_v1_passed,
             "errors": list(self.errors),
             "warnings": list(self.warnings),
         }
@@ -5568,6 +5570,19 @@ def verify_mega_hybrid_strict(
             else "structural_only"
         )
 
+    tile_strict_v1_passed = bool(
+        verify_tiles_strict_v1
+        and all_segments_passed
+        and bool(segment_results)
+        and all(
+            isinstance(seg, dict)
+            and seg.get("passed") is True
+            and isinstance(seg.get("per_tile_strict_v1"), dict)
+            and bool(seg["per_tile_strict_v1"])
+            and all(ok is True for ok in seg["per_tile_strict_v1"].values())
+            for seg in segment_results.values()
+        )
+    )
     passed = (
         (len(errors) == 0)
         and acyclicity_ok
@@ -5586,4 +5601,5 @@ def verify_mega_hybrid_strict(
         reference_equiv_checked=reference_equiv_checked,
         errors=tuple(errors),
         warnings=tuple(warnings),
+        tile_strict_v1_passed=tile_strict_v1_passed,
     )
diff --git a/tests/test_v05_cbean_capsule.py b/tests/test_v05_cbean_capsule.py
index 2e27069..ca80b70 100644
--- a/tests/test_v05_cbean_capsule.py
+++ b/tests/test_v05_cbean_capsule.py
@@ -1138,6 +1138,82 @@ bean chunk_accum(X: f32[N, 8], Lim: i32[N]) -> (Y: f32[N]) {
         audit_txt = (ROOT / "scripts" / "ci_lean_axiom_audit.py").read_text(encoding="utf-8")
         self.assertIn("Bean.Verified.CBean.bfi32_lt_pow32", audit_txt)
 
+    def test_12_hybrid_result_tile_strict_v1_passed_contract(self) -> None:
+        """Regression: verify_cbean_strict(..., verify_leaves_strict_v1=True) must not raise AttributeError."""
+        from bean_mega_verify import MegaHybridVerifyResult
+        from unittest.mock import patch
+
+        default_res = MegaHybridVerifyResult(
+            passed=True,
+            cert_tier="structural_only",
+            extern_nodes_assumed_abi=(),
+            segment_results={},
+            arena_aliasing_free=True,
+            alignment_256b_ok=True,
+            acyclicity_ok=True,
+            reference_equiv_checked=False,
+            errors=(),
+            warnings=(),
+        )
+        self.assertFalse(default_res.tile_strict_v1_passed)
+        self.assertIn("tile_strict_v1_passed", default_res.to_dict())
+        self.assertFalse(default_res.to_dict()["tile_strict_v1_passed"])
+
+        # Confirm verify_cbean_strict reads tile_strict_v1_passed cleanly on both pass and fail.
+        cap = _build_sample_capsule()
+        dims = {"M": 16, "N": 16, "K": 16}
+
+        # When verify_leaves_strict_v1=False, real verify_mega_hybrid_strict must report tile_strict_v1_passed=False.
+        rep_skip = verify_cbean_strict(
+            cap, dims, verify_lean=False, verify_hybrid_plan=True, verify_leaves_strict_v1=False
+        )
+        self.assertFalse(rep_skip.leaves_strict_v1_verified)
+        self.assertFalse(any("has no attribute 'tile_strict_v1_passed'" in e for e in rep_skip.errors))
+
+        def _fake_hybrid_fail(*args, **kwargs):
+            return MegaHybridVerifyResult(
+                passed=True,
+                cert_tier="structural_only",
+                extern_nodes_assumed_abi=(),
+                segment_results={"seg0": {"passed": True, "per_tile_strict_v1": {"op0": False}}},
+                arena_aliasing_free=True,
+                alignment_256b_ok=True,
+                acyclicity_ok=True,
+                reference_equiv_checked=False,
+                errors=(),
+                warnings=(),
+                tile_strict_v1_passed=False,
+            )
+
+        with patch("bean_mega_verify.verify_mega_hybrid_strict", side_effect=_fake_hybrid_fail):
+            rep_fail = verify_cbean_strict(
+                cap, dims, verify_lean=False, verify_hybrid_plan=True, verify_leaves_strict_v1=True
+            )
+        self.assertFalse(rep_fail.leaves_strict_v1_verified)
+        self.assertFalse(any("has no attribute 'tile_strict_v1_passed'" in e for e in rep_fail.errors))
+
+        def _fake_hybrid_pass(*args, **kwargs):
+            return MegaHybridVerifyResult(
+                passed=True,
+                cert_tier="target_validator_v1",
+                extern_nodes_assumed_abi=(),
+                segment_results={"seg0": {"passed": True, "per_tile_strict_v1": {"op0": True}}},
+                arena_aliasing_free=True,
+                alignment_256b_ok=True,
+                acyclicity_ok=True,
+                reference_equiv_checked=False,
+                errors=(),
+                warnings=(),
+                tile_strict_v1_passed=True,
+            )
+
+        with patch("bean_mega_verify.verify_mega_hybrid_strict", side_effect=_fake_hybrid_pass):
+            rep_pass = verify_cbean_strict(
+                cap, dims, verify_lean=False, verify_hybrid_plan=True, verify_leaves_strict_v1=True
+            )
+        self.assertTrue(rep_pass.passed)
+        self.assertTrue(rep_pass.leaves_strict_v1_verified)
+```

### Commit Hygiene & Status

- **Status:** **`Draft ready locally — NOT pushed / NOT opened (awaiting founder approval)`**.
- **Single focused commit:** `e599c88` (2 files, `+92/-0`, zero `lean/` changes, zero axiom changes).
- **Independent Mirror & Offline Continuity Requirement:** Race to Zero must **not** depend solely on the personal `Chokyotager/Bean` GitHub namespace. An independent archival Git mirror plus SHA-256-verified `bean-lang==0.5.3` wheel and matching `lean/` Lake workspace archive (outside personal accounts) are **planned but not yet provisioned** (`checkers/bean/upstream_pins.json` records `offline_continuity.mirrors: []` honestly). Until provisioned and upstream releases are pinned, `checkers/bean/sbean.py` fails closed on missing `bean-lang`, missing `BEAN_LEAN_DIR`, Lean version mismatch, or `verify_cbean_strict` crashes.

### Backward Compatibility Assessment

- `tile_strict_v1_passed: bool = False` has a safe default, so all existing positional and keyword callers constructing `MegaHybridVerifyResult` remain unchanged.
- No existing field names, signatures, or return types in `bean_mega_verify.py` or `bean_cbean.py` were removed or narrowed.
- `to_dict()` adds one boolean key (`"tile_strict_v1_passed"`). Existing Bean tests (`tests/test_v05_cbean_capsule.py`) pass `12/12`.

### Formal Verification & Trust-Boundary Implications

- **Fail-closed:** `tile_strict_v1_passed` is `False` whenever `verify_tiles_strict_v1=False`, `all_segments_passed=False`, `segment_results` is empty (e.g., pure-extern capsules with zero Bean leaf tiles), any segment lacks a non-empty `per_tile_strict_v1` mapping, or any single leaf tile fails `strict_v1`.
- **No trust-boundary weakening:** `verify_mega_hybrid_strict` still sets `cert_tier = "extern_assumed_abi"` whenever any `MegaExternNode` is present (never `"target_validator_v1"`), and `verify_cbean_strict` preserves `ext_suffix = "+extern_assumed_abi"`.
- **Unchanged Lean axioms & proofs:** Zero edits to `lean/` files, `Bean.Verified`, `Bean.Verified.CBean`, or `scripts/ci_lean_axiom_audit.py`.

### Motivating Race to Zero Challenges

- **Immediate unblocked families:** `A01` (causal SDPA training, `fwd` + `dQ`/`dK`/`dV`), `M02` (training GEMM, `fwd` + `dX`/`dW`), `F01`, `C08`, and all ~35+ multi-stage / training `.cbean` challenges requiring end-to-end `cbean_full_strict_v1` verification.
- Note: `M02-2` still requires Complexity Class `M` tensor limits (see `BEAN_REQUIREMENTS.md` #4) and `M01` still requires constant-shape `par` support (`BEAN_REQUIREMENTS.md` #5).

### `git diff` Summary

```text
 src/bean_mega_verify.py         | 16 +++++++++
 tests/test_v05_cbean_capsule.py | 76 +++++++++++++++++++++++++++++++++++++++++
 2 files changed, 92 insertions(+)
```

### Founder Review / Push / PR Commands (Do NOT run automatically)

```bash
# 1. Inspect the exact local commit and diff
git -C /home/hilbert/.cache/rtz-upstream-work/Bean show e599c88

# 2. Fork Chokyotager/Bean (if not already forked) and add your fork remote
gh repo fork Chokyotager/Bean --remote=false
git -C /home/hilbert/.cache/rtz-upstream-work/Bean remote add fork https://github.com/<your-account>/Bean.git

# 3. Push the single feature branch ONLY after founder sign-off
git -C /home/hilbert/.cache/rtz-upstream-work/Bean push -u fork fix/cbean-strict-hybrid-attr

# 4. Open PR on Chokyotager/Bean using the draft above
gh pr create --repo Chokyotager/Bean --head <your-account>:fix/cbean-strict-hybrid-attr --base main \
  --title "fix(cbean): expose tile_strict_v1_passed on MegaHybridVerifyResult"
```

After upstream merges and publishes a reviewed release, **do not auto-bump** — update `bean-lang` and `checkers/bean/upstream_pins.json` in a dedicated reviewed PR and revalidate all affected `.cbean` challenges under pinned Lean.

---

## 4. Review-Ready PR Draft — `Chokyotager/Bean` (`fix/gbean-v2-preserve-int-dtype`)

- **Target repository:** `Chokyotager/Bean`
- **Base branch / commit:** `main` @ `5460ec9e0fa2b2b91e6f12a751043a94eefbe0a7` (`v0.5.3`)
- **Local feature branch:** `fix/gbean-v2-preserve-int-dtype` @ `ef63e777981f6fb3e45ced79f8e6fd4a914b917e`
- **Local working copy:** `/home/hilbert/.cache/rtz-upstream-work/Bean` (isolated; `fix/cbean-strict-hybrid-attr` @ `e599c88` left untouched; **not pushed**)
- **Proposed PR Title:** `fix(gbean-v2): keep exact i32 +/-/* ops in the integer register bank`

### Root Cause & Classification

- **Classification:** Upstream `.gbean` v2 encoder bug in `bean-lang==0.5.3` (`src/bean_gbean_v2.py:4052–4057`), **NOT** a `bean_ast`, `bean_typecheck`, `bean_lower`, `bean_emit`, or Lean M03 lowering bug.
- **Direct lowering check:** `bean_ast` -> `bean_typecheck` -> `bean_lower` -> `bean_emit.emit_cpu` on `challenges/M03/v1/examples/candidate_48ops.sbean` emits pure integer C++ (`int r32 = ((r0) + (r1));`) with zero float casts.
- **Observed bug:** `UNIVERSAL_ISA_V2` already provides `add_i` (id 43), `sub_i` (id 44), and `mul_i` (id 45), and `decode_gbean_v2` decodes them cleanly. However, `encode_bean_to_gbean_v2` gated `+`/`-`/`*` on `prefer_bank == "i"`. Plain `LetStmt` bindings (`let r32 = r0 + r1`) pass `prefer_bank=None`, falling through to lines `4166–4176` where both `i32` operands are cast via `cast_f32` -> `add_f`/`sub_f` -> `cast_i32` (lossy 24-bit significand float32 round-trip corrupting exact integers with `|x| > 2^24`).
- **Separate minor round-trip quirks (NOT changed in this minimal patch):**
  1. `decode_gbean_v2` wraps decoded integer binary ops in `UnaryOp("i32", BinOp("+", ...))`, which passes `validate_sbean` static checks on `M03` but fails Race to Zero's strict straight-line M03 DAG extractor (`checkers/semantic.py`).
  2. `bean_gbean.format_bean` formats constant integer tensor indices as float literals (e.g., `x[p0, 0.0]`).

### Minimal Reproducible Example (`challenges/M03/v1/examples/candidate_48ops.sbean`)

- **Before (`bean-lang==0.5.3` / `main` @ `5460ec9`):**
  - `isa_dict`: `0:enter_par:1:1.2 1:load_tensor:1:1.6 2:cast_f32:1:1 3:add_f:1:1.5 4:sub_f:1:1.4 5:cast_i32:1:0.7 6:store_out:1:1.5 7:end_block:1:1.4`
  - Decoded `.bean` contains `let v32 = f32(v0)`, `let v33 = f32(v1)`, `let v34 = v32 + v33`.
  - Passes `validate_sbean` static checks (`True`), **fails** `verify_race_semantics("M03", ...)` (`UnaryOp` rejected).
  - Race to Zero `checkers/bean/convert.py` detects and reports `status="lossy"`, `dtype_preserved=False`, concrete `lossy_reasons`, and `semantic_equivalent=False` under `--reverify`.
- **After (`fix/gbean-v2-preserve-int-dtype` @ `ef63e77`):**
  - `isa_dict`: `0:enter_par:1:1.2 1:load_tensor:1:1.6 2:add_i:1:0.8 3:sub_i:1:0.8 4:store_out:1:1.5 5:end_block:1:1.4`
  - Zero `cast_f32`, `add_f`, `sub_f`, `cast_i32`, or `f32(` in decoded `.bean` (`let v32 = i32(v0 + v1)`).

### Test Outcome (Local Only — NOT Pushed)

- `tests/test_gbean_v2_int_dtype.py`: `Ran 1 test in 0.001s` — **OK**
- `ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 BEAN_LEAN_DIR=/home/hilbert/.cache/rtz-bean-lean/5460ec9e0fa2b2b91e6f12a751043a94eefbe0a7/lean PYTHONPATH=src python3 tests/test_gbean_v2.py`:
  - **ALL 6 `.gbean` v2 TEST & BENCHMARK SUITES PASSED in 67.1s** (440/440 total genomes, all 14 examples round-trip `0.00e+00`, 12/12 ML Lean 4 `strict_v1` verified, PyTorch not installed so differential FP64/CPU passed).

### `git diff` Summary

```text
 src/bean_gbean_v2.py             | 19 +++++++++--
 tests/test_gbean_v2_int_dtype.py | 69 ++++++++++++++++++++++++++++++++++++++++
 2 files changed, 86 insertions(+), 2 deletions(-)
```

---

## 5. Prioritised Follow-Up Upstream Candidates

Cross-referenced against [BEAN_REQUIREMENTS.md](BEAN_REQUIREMENTS.md):

1. **Packaging (`Bean` #2):** Ship the `lean/` Lake workspace (or a pinned, SHA-256-indexed archive) alongside PyPI releases so `strict_v1` does not require a separate git clone.
2. **Algorithmic verifier (`Bean` #3):** Align `verify_alg_src_strict` with `ParStmt` (currently bypassed via `verify_ml_strict` in Race to Zero's `sbean.py`).
3. **Constant `par` bounds (`Bean` #5):** Support integer-literal bounds in `par row in 0..4096` for fixed-shape decode kernels such as `M01`.
4. **Lean 4 resource isolation (`Bean` #6):** Document and support thread-count caps compatible with strict `RLIMIT_AS`, `RLIMIT_DATA`, and `RLIMIT_NPROC` sandboxes alongside cgroup RSS/PID ceilings.
5. **Verified numerical error bounds (`Bean` #7):** Extend `FPRefinement` beyond real-arithmetic stubs to verified BF16 / softmax / LSE error bounds (~60–80 ML families).
6. **Sparse & cache-cost primitives (`Bean` #8):** Add CSR/CSC/COO and block-transfer / row-permutation cost semantics (~15–20 families including `N03`).
7. **Termination & sorting (`Bean` #9):** Add verified `SortExpr` / `ScanSort` and constant-`max_iters` `WhileTileStmt` termination bridges (~15–20 families including `O02`).
8. **Complex / FFT primitives (`Bean` #10):** Native complex or verified real/imag transform primitives (~6–10 families).
9. **Declarative transforms & strict `ScheduleIR` (`Bean` #11):** Replace opaque `prepare_hook` / `custom_inits` with side-effect-free, costed transforms.
10. **Stateful optimizer controller profile (`Bean` #12):** Consolidated locally from retired `.obean` into `.sbean` v2 `#@kind opt`; upstream Bean should eventually expose a bounded declarative stateful controller profile (and Lean 4.36 ↔ 4.14 toolchain alignment).
11. **CuBeans CPU-only PT-EMC packaging & C++20 flag (`CuBeans` #13):** Optional CPU-only discovery extra so `cubeans.evolve.optimizers.PTEMCSurrogateOptimizer` (`main` @ `570a9ce2dcc81889913fdd00e5ddeadc2eee25cf`, incl. PR #3 failed-parent exclusion) can be benchmarked reproducibly without CUDA/torch at import time, plus explicit `optimizer_name="pt_emc"` default in `make_schema_proposer` (which otherwise silently falls back to `SurrogateMAPElites`), and `-std=c++20` / `CXXFLAGS` support in `cubeans/runtime/native.py` for PyTorch `2.16+`.
12. **Combinatorial IR alignment (`Bean`):** Align Race to Zero's bounded `#@kind alg` profile (`perm`, `schedule`, `network`, `dag`, `cert`, `partition_merge`) with upstream Bean once contracts stabilize, keeping one coherent ecosystem rather than a competing general-purpose language.
13. **Certificate receipts & content-addressed sub-DAG reuse (`Bean` #14–#15):** Standardised canonical receipt schema and hash-addressed lemma reuse for larger multi-stage designs.
