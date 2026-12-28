# Trusted Computing Base (TCB) & 4-Way Scientific Verification Split

> **A valid proof of an incomplete or flawed specification is NOT complete scientific correctness.**

Race to Zero splits verification into **four independent scientific layers** so contributors and reviewers never confuse a proof of the wrong model, a clean compile, or a fast timing run with ground truth.

---

## 1. The four-way scientific verification split

| Pillar | Core question | How Race to Zero checks it | What failure or omission means |
|---|---|---|---|
| **A. Specification correctness** | Does the frozen race contract faithfully capture the real mathematical task, required gradients (`dQ/dK/dV`, `dX/dW`, …), numerical model, tolerances, resource limits, cost metric, and exclusions? | Human scientific review, two-reviewer sign-off, independent reference oracle, negative counterexamples, and published exclusions (`challenges/contracts/races.json`, `challenges/<ID>/v1/`) | Even a kernel-checked Lean proof only proves adherence to a *broken* contract—not real correctness. Must bump `spec_version` and re-verify. |
| **B. Candidate correctness** | Does the submitted plan / `.sbean` v1 artifact satisfy the frozen mathematical specification, gradient obligations, resource bounds, and derived integer cost? | Static allowlist (`sbean.py`), `analyze_sbean_resources()`, `checkers/semantic.py`, pinned **Lean 4** kernel replay + axiom audit (`check_axioms.py`), and 10-dimension `checkers/pipeline.py` | Syntax validity or Bean compilation alone **never** implies mathematical correctness (e.g., `m03_wrong_math_valid_sbean.sbean`, `a01_parser_fixture_copy.sbean`). |
| **C. Translation correctness** | Does the compiled / lowered executable (`.bean` → LLVM/CUDA/HIP/PTX/host wrapper) preserve the semantics of the verified candidate across supported targets? | Pinned Bean `strict_v1` checking (when Lean `v4.36.0` is verified), isolated build manifests binding source/compiler/binary digests, explicit disclosure of `.cbean` host hooks & vendor lowering trust, and post-lowering numerical checks | Verified math on real numbers does **not** guarantee bitwise floating-point equivalence or bug-free downstream vendor compilers (`ptxas`, LLVM, cuBLAS, etc.). |
| **D. Empirical correctness** | On matched, isolated real hardware, does the reconstructed artifact produce accurate outputs/gradients and genuinely lower elapsed wall-clock latency? | Fresh confirmation inputs, paired randomised-order protocol (10 warm-ups, 30 paired blocks, CUDA events + host timer, full fwd+bwd+prep/transfer/reduction), 9-workload calibration (supplementary), `T0–T3` tiers + 8 flags, **distinct-org replication** (`T2`) | Even a signed hardware-attested report proves signature/payload integrity only—**never** independent proof of physical elapsed-time integrity or record eligibility. |

---

## 2. Full TCB inventory (current state)

| Component | Exact version / scope | What is trusted | Mitigation / boundary |
|---|---|---|---|
| **Lean 4.14.0 kernel** *(local checkers)* | `leanprover/lean4:v4.14.0` (`checkers/lean/`) | Lean kernel type checker + `propext`, `Classical.choice`, `Quot.sound` (zero external deps, zero `sorryAx`/`native_decide`/custom axioms) | Smallest formal core; replayable offline on any clean checkout; never advertised as Bean `strict_v1` equivalence |
| **Lean v4.36.0 + `bean-lang==0.5.3` (`strict_v1`)** | PyPI `bean-lang==0.5.3`, tag `v0.5.3`, commit `5460ec9e0fa2b2b91e6f12a751043a94eefbe0a7` (MIT, `dependencies = []`) | Bean parser, elaboration frontend, `bean_ast`, `bean_cbean`, `bean_verify_strict`, and Lean `v4.36.0` kernel | Kept fail-closed on missing toolchain/dir; isolated `python3 -I` subprocess (cgroups v2/containers required in prod); known upstream bug `bean_cbean.verify_cbean_strict:75` (`MegaHybridVerifyResult.tile_strict_v1_passed`) fails closed |
| **OpenSSL** *(cryptographic signing & PQ)* | Host `OpenSSL 3.6.5` (`>= 3.5` required for PQ `ML-DSA-65`) | Libcrypto implementations of SHA-256, `Ed25519`, NIST FIPS 204 `ML-DSA-65`, FIPS 205 `SLH-DSA-*` | Hybrid default **`hybrid-ed25519-ml-dsa-65`** requires *both* classical and PQ signatures to verify; fails closed if OpenSSL `< 3.5` checks `ML-DSA-65` |
| **Python runtime & stdlib** | Python `>= 3.11` (`pyproject.toml`: `dependencies = []` core) | Interpreter, `json`, `hashlib`, `ast`, `subprocess`, `resource` used by `challenges/`, `checkers/`, `comms/`, `tools/`, `transparency/`, `optimisers/` | Minimal dependency surface (zero third-party mandatory pip deps); strict duplicate-key/depth/byte parsers; pure-stdlib PR CI |
| **Node.js / Astro static build** | Node `22.23.4` (`.nvmrc`), locked `package-lock.json` (`astro`, `vitest`, `@playwright/test`, `typescript`) | Static bundler & client JS emitting `dist/` (`scripts/verify-dist.mjs` gate) | Zero backend runtime or secrets; `verify-dist.mjs` scans every file; pre-release npm licence/dependency audit required before competitive launch |
| **GitHub Actions, Pages & Sigstore** | Standard `ubuntu-latest` runners; 40-char SHA-pinned Actions (incl. `actions/attest-build-provenance@4d101475d8b20a2381f78447822ac1eab6504dd8 # v4.2.2`) | Build VM integrity, OIDC token issuance, Fulcio/Rekor attestation transparency, Pages CDN serving | Manual `workflow_dispatch` with `confirm_release: true`, read-only `build` separate from `attest` and `deploy`; independent local `rtz verify` checks snapshots offline |
| **Maintainer keys & human reviewers** | Initial owner `@Chokyotager`; offline keys (`transparency/keys/keyring.json`, zero private keys in git) | Honest code review, spec sign-off, dispute resolution, key custody | Target **2-of-3** maintainers & distinct second independent reviewer required before competitive launch; external C2SP witnesses + Apache-2.0 forkability limit unilateral power |
| **Downstream vendor compilers & GPU hardware** *(future GPU runs)* | CUDA/HIP/LLVM/`ptxas`, GPU drivers, silicon, timers, power/thermal firmware | Faithfully execute lowered instructions and report clocks accurately | Outside Lean proof boundary; disclosed explicitly on every receipt; checked against independent higher-precision references + distinct-org `T2` replication |

---

## 3. Honest remaining assumptions

1. **Specification gap:** no formal checker can prove that a race contract covers the real-world ML or scientific problem users care about; missing gradients, wrong tolerances, or uncharged helper work can only be caught by scientific review, counterexamples, and bug bounties (50 pilot points).
2. **Real vs floating-point arithmetic:** real-arithmetic proofs never prove bitwise IEEE-754 / BF16 / FP16 equivalence or absence of overflow/underflow/subnormal surprises.
3. **Host/runtime isolation:** Python `RLIMIT_AS`/`RLIMIT_DATA`/`RLIMIT_NPROC` cannot safely cap Lean 4's multi-GB virtual arena; production checker and GPU workers require OS-level cgroups v2 / container / microVM isolation.
4. **In-process optimiser reflection:** current `.obean` v1 restricts AST strictly to safe arithmetic, blocking reflection; any future non-`.obean` native/Python optimiser must execute in a separate OS process so it cannot inspect `task._evaluator.__closure__`.
5. **Physical hardware & clock honesty:** cryptographic signatures and even standard hardware TEE attestation do not prove physical elapsed-time integrity on their own.
6. **Single-maintainer bootstrap:** until a second independent human maintainer/reviewer and external checkpoint witnesses are active, canonical GitHub merge/admin still trusts `@Chokyotager` (mitigated by public git history and forkability).
