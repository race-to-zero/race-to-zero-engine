# M02 · GEMM training projection (v1)

- **Domain / Family:** `ml` / Matrix kernels
- **Operational status:** `draft` (closed; never auto-activated)
- **Live maturity level:** `1` (`SPECIFIED`) · target `3` (`FORMALISED`)
- **Requires backward:** `True` (`dX, dW`)
- **Cost metric:** `Temporary tensor bytes read and written under a scratch cap` (`timing_only=False`)
- **Accepted kinds:** `bean, cbean`

## Task
Schedule X times transposed W, dX and dW jointly. Include required layout conversions.

## Required Result
BF16, no bias. Match Y, dX and dW with fixed strides.

## Training Projection Scope
- `X[M, 4096] @ W[11008, 4096]^T`, `M in {128, 2048}`, BF16, no bias, covering forward `Y` and backward `dX`, `dW` jointly.
- Forward-only savings may never be advertised as training performance.
- No `.sbean` or Lean checker exists yet; remains honestly at **Level 1 (`SPECIFIED`)** and `activation_status = "draft"`.

## Blockers Before Activation
- Missing Lean soundness proof and .sbean reference/baseline covering Y, dX, dW temporary-tensor byte accounting and layout conversions.
- Scratch cap, launch budget, BF16/FP32 tolerances, and fixed PRNG seeds pending freeze.
- Non-triviality audit pending to check whether a dense baseline is already optimal under the byte-traffic metric.
- CuBeans specs/gemm/ (8 specs) needs direct checkout verification; gpu-mode/reference-kernels (gm) licence review required.
