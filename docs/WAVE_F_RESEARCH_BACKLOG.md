# Wave F Research Backlog (Strictly Staged — Not Activated)

> **Status:** `staged_not_activated` (`auto_activated: false`)  
> **Manifest:** [`challenges/wave_f/manifest.json`](../challenges/wave_f/manifest.json)

## Wave E Batch 1 Activated Predecessors (8 families / 24 cases)
Wave E Batch 1 activated 8 zero-degeneracy v2 successors running on compiled pure core Lean `4.14.0` checkers:
- `CoupledHierarchySchedule`: `ML024 v2`, `ML031 v2`, `ML053 v2`, `ML065 v2`, `ML066 v2`, `ML081 v2`
- `JointCommComputeSchedule`: `ML032 v2`, `ML085 v2`

All frozen `v1` packages and all `30` `solved_archive` entries remain untouched.

## Deferred from Wave E Batch 1 — Non-Triviality Gate
- **`OddPolyDAGApprox` (`ML061 v2`, `ML062 v2`, `ML063 v2`)**: `PolyDAGApprox.lean` does not currently enforce structural odd parity (`P(-x) = -P(x)`), so `signOne` on a positive interval `[lo, 1]` permits the trivial constant `const(1, 1)` (`cost = 0`). Before activating `ML061 v2` / `ML062 v2`, formalize a structural parity-tagged 3-sort matrix-polynomial DAG checker prohibiting degree-0/1 trivial shortcuts and accounting for rectangular `gram_l` vs `gram_r` asymmetry.
- **Frozen v1 observations (left immutable)**: Wave D `ML029-2 v1` (PR `#1638`) achieved verified cost `0` and `ML013-2 v1` (PR `#1634`) achieved cost `1` under their frozen v1 contracts. Future v2 polynomial contracts must pass an explicit degree-0/1 minimax anti-triviality proof before opening.

## Staged Wave F Pillars (Prioritizing Parameterized, Generalizable ML/LLM Discovery)
1. **`OddPolyDAGApprox`** — `ML061 v2`, `ML062 v2`, `ML063 v2` (Muon / Newton-Schulz odd polynomial DAGs).
2. **`CausalJointBilinear`** — `ML014 v2` (joint forward + backward linear layers without `dY` leakage).
3. **`ComparatorNetworkExt`** — `O02 v2` (unrestricted oblivious Top-k, lifting `VERIFIER_LIMITED`).
4. **Scaled weighted rematerialization** — `A01 v2` (causal attention fwd+bwd live-range scheduling).
5. **Held-out generalization** — `ML005 v2` (ternary), `ML034 v2` (INT4), `ML042 v2` (general Hadamard).
6. **Parametric multi-size tracks** — `GEN01`–`GEN05` (matrix-chain, memory-aware DAG, sparse GEMV CSE, attention tiling, comparator network generators).
7. **Declarative `.sbean` v2.x verifier extensions** — `SBEAN-EXT-01`..`06` (`err_dag`, `online_sched`, `scaled_fp_dag`, `assoc_scan`, `bound_cert`, `ef_comm_dag`) covering the remaining 16 ML Frontier roadmap families.

## Mandatory Gates
Every Wave F family requires pure core Lean `4.14.0` soundness (standard axioms only), anti-triviality headroom verification, positive/negative `.sbean` fixtures, clean-room Apache-2.0 provenance, cross-repo activation parity, and explicit founder approval before opening.
