# Upstream Proposals for `Chokyotager/Bean` and `Chokyotager/CuBeans`

> **Governance & safety status:** Review-ready upstream proposals derived strictly from packages, commits, and source files **inspected directly on this workstation on 2026-12-30**. **Zero external pushes, issues, or pull requests have been opened.** Race to Zero remains pinned to reviewed revisions per [`checkers/bean/upstream_pins.json`](../checkers/bean/upstream_pins.json). Founder approval is required before pushing any branch or opening any external PR.

---

## 1. Inspected Local Environment & Revisions (Verified 2026-12-30)

| Component | Location / Environment | Inspected Version / Commit | Exact Notes |
|---|---|---|---|
| `bean-lang` (`racetozero` conda env) | `/home/hilbert/miniconda3/envs/racetozero/lib/python3.14/site-packages/` | **`0.5.3`** | `bean_ast` (38 dataclasses; 35 concrete), `bean_typecheck` (11 dtypes, 32 binops, 42 unaryops), `bean_cbean`, `bean_gbean_v2`, `bean_verify_strict`, `bean_mega_verify` directly inspected |
| `Chokyotager/Bean` isolated git clone | `/home/hilbert/.cache/rtz-upstream-work/Bean` | Base `main` @ `5460ec9` (`v0.5.3`); local branches `fix/cbean-strict-hybrid-attr` @ **`e599c88`**, `fix/gbean-v2-preserve-int-dtype` @ **`ef63e77`** | Local drafts only; **not pushed** |
| Bean Lean workspace | `/home/hilbert/.cache/rtz-bean-lean/5460ec9e0fa2b2b91e6f12a751043a94eefbe0a7/lean` | Matching `5460ec9` | Separate from PyPI wheel (wheel omits `lean/`) |
| `bean-lang` (`cubeans` conda env) | `/home/hilbert/miniconda3/envs/cubeans/` | **`0.5.2`** | Older than `0.5.3` pin — triggers mismatch |
| `cubeans` (`cubeans` conda env) | `/datab/CuBeans` (editable) and `/data/CuBeans` | **`0.1.0a1`** @ **`99bbba880dfc271e740c230f0dfe268a6eadc125`** | Includes PR #1 (`4b9441b0`/`9dfd6bf2`) + `dd25878a` PT-EMC replica-exchange sign fix |
| `torch` / `triton` / `numpy` (`cubeans` env) | `/home/hilbert/miniconda3/envs/cubeans/` | `torch 2.16.0`, `triton 3.9.0`, `numpy 2.5.5` | Importing `cubeans` live-reproduced the C++17/C++20 `RuntimeWarning` below |
| `lean` / `elan` | `/home/hilbert/.elan/toolchains/` | Active default **`4.14.0`**; installed: `v4.14.0`, `v4.34.0-rc1`, `v4.36.0` | Race to Zero checkers use Lean `4.14.0`; Bean `strict_v1` requires `v4.36.0` |
| `racetozero` env `cubeans`/`torch`/`triton`/`numpy` | `/home/hilbert/miniconda3/envs/racetozero/` | **Not installed** | Clean separation for pure-stdlib / Lean CPU verification |

---

## 2. Proposal B1 — `Chokyotager/Bean`: Expose `tile_strict_v1_passed` on `MegaHybridVerifyResult`

- **Status:** Local draft committed at **`e599c88`** on branch `fix/cbean-strict-hybrid-attr` (`/home/hilbert/.cache/rtz-upstream-work/Bean`) — **NOT pushed / NOT opened**.
- **Inspected bug in installed `bean-lang==0.5.3`:**
  - `bean_cbean.py:1474` inside `verify_cbean_strict(...)` evaluates:
    ```python
    if verify_leaves_strict_v1 and not hv.tile_strict_v1_passed:
        all_leaves_ok = False
    ```
  - `bean_mega_verify.MegaHybridVerifyResult` defines only 10 fields:
    `['passed', 'cert_tier', 'extern_nodes_assumed_abi', 'segment_results', 'arena_aliasing_free', 'alignment_256b_ok', 'acyclicity_ok', 'reference_equiv_checked', 'errors', 'warnings']`.
  - `hasattr(MegaHybridVerifyResult, "tile_strict_v1_passed")` is **`False`** in installed `0.5.3`.
  - Because `bean_cbean.py:1476` catches `Exception`, the `AttributeError` silently downgrades valid capsules to `passed=False`, `hybrid_arena_verified=False`, `leaves_strict_v1_verified=False`.
- **Minimal reproducer (using installed `bean-lang==0.5.3`):**
  ```bash
  python3 -c "
  import bean_cbean, bean_mega_verify, inspect
  print('has attr:', hasattr(bean_mega_verify.MegaHybridVerifyResult, 'tile_strict_v1_passed'))
  print('fields:', list(bean_mega_verify.MegaHybridVerifyResult.__dataclass_fields__))
  src = inspect.getsource(bean_cbean.verify_cbean_strict)
  print([l for l in src.splitlines() if 'tile_strict_v1_passed' in l])
  "
  ```
- **Proposed specification:** Add `tile_strict_v1_passed: bool = False` (plus `to_dict()` entry) to `MegaHybridVerifyResult`, set `True` only when `verify_tiles_strict_v1 and all_segments_passed and bool(segment_results)` and every segment has `passed is True` plus a non-empty `per_tile_strict_v1` dict where all values are `True`. Preserves `+extern_assumed_abi` tainting and fails closed on empty/pure-extern capsules.
- **Affected Race to Zero families:** Multi-stage `.cbean` training capsules (`A01`, `M02`, `F01`, `C08`, etc.).
- **Trust-boundary impact:** None weakened; strictly fail-closed; zero `lean/` edits.

---

## 3. Proposal B2 — `Chokyotager/Bean`: Preserve Exact `i32` Register Bank in `encode_bean_to_gbean_v2`

- **Status:** Local draft committed at **`ef63e77`** on branch `fix/gbean-v2-preserve-int-dtype` (`/home/hilbert/.cache/rtz-upstream-work/Bean`) — **NOT pushed / NOT opened**.
- **Inspected bug in installed `bean-lang==0.5.3` (`bean_gbean_v2.py:4052–4057`, `4166–4176`):**
  ```python
  # Lines 4052-4057
  if e.op in ("floordiv", "bit_and", "bit_or", "bit_xor", "shl", "shr") or (
      prefer_bank == "i"
      and e.op in ("+", "-", "*")
      and _is_exact_int_operand(e.lhs, cur_env)
      and _is_exact_int_operand(e.rhs, cur_env)
  ):
  ```
  - Plain `LetStmt` bindings pass `prefer_bank=None`, so exact `i32` `+`/`-`/`*` fall through to lines `4166–4176`:
    `cast_f32` -> `_BINOP_F_TO_V2[e.op]` -> `cast_i32`.
  - Lossy FP32 round-trip corrupts exact integers with `|x| > 2^24`.
- **Proposed specification:** Keep exact `i32` `+`/`-`/`*` in the `i` register bank (`add_i`, `sub_i`, `mul_i`) when `prefer_bank != "f"` and both operands satisfy `_is_exact_int_operand`.
- **Additional follow-up note (not in `ef63e77`):** `decode_gbean_v2` wraps integer binary ops in `UnaryOp("i32", BinOp(...))`, which differs from straight-line `BinOp` ASTs accepted by Race to Zero's strict extractor. Document or add a canonical lossless decode flag in a separate PR.
- **Trust-boundary impact:** Improves soundness (removes silent FP32 rounding of exact integer ops).

---

## 4. Proposal B3 — `Chokyotager/Bean`: Support `ParStmt` in `verify_alg_src_strict`

- **Status:** `proposal_not_implemented`.
- **Inspected line in installed `bean-lang==0.5.3`:** `bean_verify_strict.py:898`:
  ```python
  raise ValueError(f"Unsupported Alg stmt in strict_v1: {type(st).__name__}")
  ```
  Only `IfStmt` and `ForStmt` (lines `871–897`, among the inspected block) are serialized to `AlgStmt` before line `898`.
- **Minimal reproducer:** Pass any `BeanProgram` containing a top-level `ParStmt` (e.g., `par p in 0..B { ... }`) to `bean_verify_strict.verify_alg_src_strict(...)`.
- **Proposed specification:** Either lower bounded `ParStmt` deterministically to `AlgStmt.forLoop` with a proved independence precondition (no loop-carried mutable dependency) or formally document `verify_ml_strict` as the canonical entry point with a shared soundness lemma.

---

## 5. Proposal B4 — `Chokyotager/Bean`: Package `lean/` Workspace Archive & Support Thread-Cap Flag

- **Status:** `proposal_not_implemented`.
- **Observed fact:** `bean-lang==0.5.3` PyPI wheel does not bundle `lean/` (confirmed: separate clone at `/home/hilbert/.cache/rtz-bean-lean/5460ec9e0fa2b2b91e6f12a751043a94eefbe0a7/lean` is required). Additionally, no SHA-256 digest is pinned in `upstream_pins.json` (`pypi_wheel_sha256: null`).
- **Proposed specification:**
  1. Publish a versioned, SHA-256-indexed `lean/` Lake workspace tarball alongside each PyPI release asset (plus wheel digest).
  2. Add an explicit single-threaded / `-j 1` flag for Lean invocations so sandboxed workers with `RLIMIT_AS` (8 GiB) / `RLIMIT_NPROC` do not hit thread-arena `EAGAIN` errors.
  3. Provide Lean termination lemmas for constant-`max_iters` `WhileTileStmt` and `Bean.Verified.ScanSort` refinement lemmas for `SortExpr`.

---

## 6. Proposal C1 — `Chokyotager/CuBeans`: Emit `-std=c++20` (and Honor `CXXFLAGS`) in `cubeans/runtime/native.py`

- **Status:** `proposal_not_implemented` (live-reproduced 2026-12-30).
- **Inspected file:** `/datab/CuBeans/cubeans/runtime/native.py` lines `99–109`:
  ```python
  cmd = [
      cxx, "-O3", "-std=c++17", "-shared", "-fPIC",
      ...
  ```
- **Live observed failure (2026-12-30, `cubeans` conda env, `torch 2.16.0`, commit `99bbba88`):**
  ```text
  /datab/CuBeans/cubeans/runtime/native.py:116: RuntimeWarning: [cubeans] C++ TORCH_LIBRARY dispatcher build failed; falling back to Python custom_op:
  In file included from .../torch/include/torch/extension.h:6,
                   from /datab/CuBeans/cubeans/csrc/cubeans_dispatch.cpp:10:
  .../torch/include/torch/csrc/api/include/torch/all.h:9:2: error: #error C++20 or later compatible compiler is required to use PyTorch.
  ```
- **Minimal reproducer:**
  ```bash
  /home/hilbert/miniconda3/envs/cubeans/bin/python3 -c "import cubeans"
  ```
- **Proposed specification:**
  1. Detect PyTorch major/minor version (or header requirement) and use `-std=c++20` when `torch >= 2.16` (or default to `-std=c++20` when supported by `cxx`).
  2. Respect `os.environ.get("CXXFLAGS")` via `shlex.split(...)` appended after the default flags (with explicit opt-out safety).
  3. Add a unit test checking generated `cmd` flags for both `torch < 2.16` and `torch >= 2.16` plus custom `CXXFLAGS`.
- **Trust-boundary impact:** None (host runtime dispatch compilation only; never inside Lean proof TCB).

---

## 7. Proposal C2 — `Chokyotager/CuBeans`: Align `make_schema_proposer(..., optimizer=None)` with `resolve_optimizer(None)`

- **Status:** `proposal_not_implemented` (verified directly in `/datab/CuBeans/cubeans/evolve/optimizers.py:1486–1535`).
- **Inspected divergence (`99bbba88`):**
  - `resolve_optimizer(None)` (`optimizers.py:1486–1493`) returns **`PTEMCSurrogateOptimizer()`**.
  - `make_schema_proposer(schema, optimizer=None)` (`optimizers.py:1505–1535`) bypasses `resolve_optimizer(None)` and returns **`SurrogateMAPElites(...)`** (`cubeans.evolve.surrogate.SurrogateMAPElites`).
- **Proposed specification:** Document the intentional difference explicitly in the API reference OR route `make_schema_proposer` through a single explicit default parameter (`optimizer="surrogate_map_elites"` vs `"pt_emc"`) so callers never silently receive a different algorithm than expected. Race to Zero continues passing `optimizer="pt_emc"` explicitly.

---

## 8. Proposal C3 — `Chokyotager/CuBeans`: CPU-Only Optimizer Packaging & Lazy Import of `runtime.native`

- **Status:** `proposal_not_implemented` (verified in `/datab/CuBeans/pyproject.toml` and `/datab/CuBeans/cubeans/__init__.py`).
- **Observed facts:**
  - `pyproject.toml` declares `dependencies = ["bean-lang>=0.5.2"]`, `[project.optional-dependencies]` has `evolve = ["scikit-learn>=1.3", "numpy>=1.24"]`, `torch = ["torch>=2.2"]`.
  - However, `import cubeans` (`cubeans/__init__.py`) imports `cubeans.runtime` and tries importing `cuda_graph`, `bench`, `evolve`, `mega`, `nn`, `ops`, `optim` — triggering the C++ `TORCH_LIBRARY` compile warning on import when `torch` is installed.
- **Proposed specification:** Guard native C++ dispatcher compilation strictly behind lazy first-use in `ops`/dispatch (never at `import cubeans` time), and add an isolated CPU-only CI test importing `cubeans.evolve.optimizers.PTEMCSurrogateOptimizer` with `torch` absent.
- **Note on `bean-lang` pin:** `CuBeans` `pyproject.toml` requires `bean-lang>=0.5.2`, while the local `cubeans` conda env still has `0.5.2` installed (below Race to Zero's `0.5.3` pin). Update local dev env only separately when validating end-to-end compatibility.

---

## 9. Pin-Upgrade & Governance Checklist (Mandatory Before Changing Pins)

1. Wait for founder review and explicit authorization before pushing `e599c88`, `ef63e77`, or opening any GitHub issue/PR on `Chokyotager/Bean` or `Chokyotager/CuBeans`.
2. After upstream merges and tags a release, record exact commit SHA, wheel SHA-256, and Lean toolchain version in `checkers/bean/upstream_pins.json`.
3. Revalidate every affected `.bean`/`.cbean` challenge under pinned Lean and pass full CI before bumping any pin.
4. Never silently weaken `verify_leaves_strict_v1`, `extern_assumed_abi` tainting, or Lean axiom allowlists.
