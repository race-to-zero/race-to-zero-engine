# M01 · Streaming GEMV for decoding (v1)

- **Domain / Family:** `ml` / Matrix kernels
- **Operational status:** `draft` (closed; never auto-activated)
- **Live maturity level:** `1` (`SPECIFIED`) · target `2` (`EXECUTABLE`)
- **Requires backward:** `False`
- **Cost metric:** `None` (`timing_only=True`)
- **Accepted kinds:** `cbean, bean`

## Task
Search row groups, lane mapping, reduction layout and load width under a fixed workspace.

## Required Result
BF16 row-major weights, one vector, matched accumulation and output policy. Rotate weights beyond L2.

## Timing-Only Status
- Row-major BF16 weights (`4096x4096`, `11008x4096`), single vector, mandatory L2 weight rotation.
- `proposed_work_unit` is **`null`** (`timing_only = true`): no record eligibility.
- No `.sbean` or Lean checker exists yet; remains honestly at **Level 1 (`SPECIFIED`)** and `activation_status = "draft"`.

## Blockers Before Activation
- proposed_work_unit is null: TIMING ONLY — ineligible for proved work records until a non-trivial modelled block-transfer metric exists.
- Missing BF16 tolerances, accumulation policy, fixed workspace cap, PRNG seeds, and L2 weight-rotation harness verification.
- Missing pinned PyTorch/CUDA/CuBeans references and approved isolated GPU paired measurements (10 warm-ups, 30 paired blocks).
- gpu-mode/reference-kernels (gm) uses the June 9 Researcher Reciprocity License — legal/founder review required before any asset reuse.
