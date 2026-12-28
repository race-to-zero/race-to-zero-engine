# A01 · Causal SDPA training (v1)

- **Domain / Family:** `ml` / Attention and context
- **Operational status:** `draft` (closed; never auto-activated)
- **Live maturity level:** `1` (`SPECIFIED`) · target `3` (`FORMALISED`)
- **Requires backward:** `True` (`dQ, dK, dV`)
- **Cost metric:** `Scalar multiply-adds in all scored contractions including padding and recomputation` (`timing_only=False`)
- **Accepted kinds:** `json_plan, bean, cbean`

## Task
Cover the lower triangle with allowed dense tiles. Skip empty tiles and reuse backward work.

## Required Result
Contiguous BHSD, no dropout. Match O and dQ, dK, dV with causal diagonal included.

## Scope & Tile-Plan-Only Caveat
- Contiguous BHSD, `B=2, H=8, N in {512, 1024, 2048}, D in {64, 128}`, dropout `0`, BF16, forward `O` + backward `dQ, dK, dV`.
- `demo-causal` (`A01-1` forward slots only, 147,456 → 143,360) does **not** score the training race.
- `checkers/lean/RaceToZero/A01Training.lean` is explicitly **`tile_plan_only`** — it does NOT prove BF16 rounding, softmax stability, or full floating-point `dQ/dK/dV` equivalence.
- No `.sbean` reference/baseline exists yet; remains honestly at **Level 1 (`SPECIFIED`)** and `activation_status = "draft"`.

## Blockers Before Activation
- RaceToZero.A01Training is tile_plan_only: proves causal coverage, multiplicity, reduction order, SRAM/launch caps, and scalar MAC count ONLY.
- Unproved: BF16/FP32 rounding & error bounds, softmax (exp/max/sum/div) & stability, 1/sqrt(D) scaling, dS elementwise backward, full mathematical dQ/dK/dV equivalence, HBM traffic, and CUDA/PTX lowering.
- Synthetic PRNG seeds, BF16 tolerances (rtol/atol), memory/scratch/launch caps, frozen baseline plan, and two-operator paired GPU measurements remain pending.
- Host Lean 4.14.0 mismatches Bean v0.5.3 pinned v4.36.0; CuBeans specs/attention/ listing needs direct upstream checkout verification.
