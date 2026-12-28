# N03 · Sparse matrix times vector (v1)

- **Domain / Family:** `general` / Numerical and scientific computing
- **Operational status:** `draft` (closed; never auto-activated)
- **Live maturity level:** `1` (`SPECIFIED`) · target `3` (`FORMALISED`)
- **Requires backward:** `False`
- **Cost metric:** `Block transfers including reordering` (`timing_only=False`)
- **Accepted kinds:** `json_plan, bean, cbean`

## Task
Reorder fixed sparse rows to reuse x blocks.

## Required Result
Restore row order and preserve every nonzero contribution.

## Tutorial Anchor & Missing Primitives
- Unranked tutorial `demo-spmv` (`N03-1`, 8x8 blocks of 64x64 matrix): baseline **21** reads, worked example **12** reads (exhaustive minimum across 40,320 permutations; 17 tied orders; first min at trial 1,235).
- Core Lean tutorial checker: `checkers/lean/RaceToZero/N03.lean` (covers x-block reads only, ignores static `W` and output reordering writes).
- No `.sbean` reference/baseline or generalized competitive Lean package exists yet; remains honestly at **Level 1 (`SPECIFIED`)** and `activation_status = "draft"`.

## Blockers Before Activation
- No generalized .sbean reference/baseline yet (current Lean tutorial checker RaceToZero.N03 covers only the 8-row N03-1 x-block-read puzzle).
- Competitive sparse patterns (64x64, 256x256, 1024x1024), cache hierarchy parameters, and output-row reordering write costs are not yet frozen.
- Strong baselines (e.g., RCM / greedy locality ordering) and two-reviewer approval remain pending.
