# Data-Only Automatic Activation Policy (DRAFT — DISABLED)

> **Status:** `enabled: false` (requires independent human security & governance review before activation)
> **Scope:** Data-only challenge instances emitted by **already-approved** generator versions within explicitly authorised parameter envelopes.

## 1. Hard Boundaries (Never Weakened)
- **Disabled by default:** `auto_activate_data_only: false` in production config and workflows.
- **No verifier/code changes:** this policy **never** modifies Lean modules, `.sbean` parsers, screening rules, signing keys, or workflow permissions.
- **No contributor executable generators:** only pinned, reviewed generator modules inside `race-to-zero-engine/tools/` may emit candidates.
- **No arbitrary network ingestion:** external workload atlases must pass offline `SHA256SUMS` verification and licence clearance before entering an envelope.
- **No production signing keys in generation jobs.**
- **No autonomous optimiser promotion or official GPU benchmarking.**

## 2. Proposed Envelope Requirements (Per Approved Generator)
Each authorised envelope entry must specify:
1. `generator_module` + exact Git commit SHA / SHA-256 digest
2. `verifier_family` + pinned Lean theorem name
3. Explicit numeric bounds (`min_*`, `max_*` dimensions, `max_events`, `max_ops`, `max_makespan`)
4. Quality gates: `quality_ok == true`, independent reference strictly beats naive baseline, non-equivalence verified against `open_races.json` & `equivalence_registry.json`, CPU-feasible Lean replay (`≤ 30s`, `≤ 1 GB RSS`), negative fixtures (wrong-answer + cost-understatement) rejected
5. Rate limit: bounded daily case budget and automatic circuit breaker if any generated candidate fails Lean replay or negative checks.

## 3. Activation State Machine
`generated` → `proof_verified` → *(envelope match + circuit breaker healthy + human policy enabled)* → `release_authorised` → `production_active`.

While `auto_activate_data_only: false`, every generated batch stops at `proof_verified` pending human review and explicit release authorisation.
