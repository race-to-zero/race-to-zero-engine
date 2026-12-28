# Race to Zero GPU Benchmarking Harness — Operator Runbook

> **Status: Offline CPU harness only.** `gpu_dispatch_enabled` defaults to `False`. All three pilot suites (`A01`, `M01`, `M02`) remain `draft`. No real GPU benchmarks have been executed yet.

This directory implements the strict, pure-stdlib Python policy, manifest verification, pre-timing gate, paired statistics, and host-quarantine logic described in `Race-to-Zero-Agent.md` (§3, §6, and *Prevent reward hacking before accepting records*).

## Module Map

| File | Responsibility |
|---|---|
| `suites.py` | Frozen pilot workload metadata (`A01`, `M01`, `M02`), shape cases, and separate held-out confirmation specs. |
| `manifest.py` | Signed job manifest schema, safe JSON parser, HMAC-SHA256 offline verification, expiry/replay/revocation/hash-binding checks, and hook/binary/shell rejection. |
| `gates.py` | Higher-precision numerical reference check (with NaN/Inf and zero/near-zero/subnormal guard), mandatory backward gradients (`dQ/dK/dV`, `dX/dW`), precision/layout match, complete suite check, input mutation/canary guard, held-out separation, work-shift anomaly check, and record-vs-timing classifier. |
| `protocol.py` | Paired benchmarking statistical engine (10 warm-ups, 30 randomized alternating paired blocks, geometric mean, deterministic 95% paired bootstrap CI, separate cold-compile and host end-to-end reporting, and `gpu_pending` / `provisional` / `reproduced` tier rules). |
| `controller.py` | Default-disabled dispatch controller, proposed 2.0 GPU-hr/day pilot budget, per-job timeout/memory/thermal caps, one-job-per-device lock, local/central emergency stops, fair-share queue stub, and host quarantine state machine. |

## 1. Dedicated Isolated Host Rules (Mandatory)

- **Dedicated approved hosts only.** Never run the public queue on volunteers' personal machines.
- **NEVER connect a GPU host as a public GitHub Actions self-hosted runner.**
- **Zero network inside the worker.** Outbound and inbound network access must be blocked at the container/VM/firewall boundary.
- **Zero secrets, credentials, or personal mounts.** Never pass GitHub tokens, SSH keys, signing keys, home directories, or host Docker/IPC sockets into the worker.
- **No arbitrary shell or contributed code.** Execute only reviewed, pinned, internally generated artifacts from approved templates. Reject uploaded scripts, binaries, `.lean`/`.olean`/`.bean`/`.gbean`/`.cbean` files, custom initializers, compiler flags, or hooks.
- **Single job per device.** Enforce exclusive device locking and immutable verified or per-job caches.
- **Fail closed.** If isolation attestation is missing or incomplete, `IsolationStatus.verify()` blocks dispatch.

## 2. Offline Manifest Signing & Key Management

- **Current pure-CPU harness (`manifest.py`)** uses `HMAC-SHA256` strictly with caller-supplied / test key bytes (`>= 16` bytes) so unit tests run with zero external dependencies and **zero hardcoded production keys**.
- **Production requirement:** Replace shared-secret HMAC signing with **asymmetric detached signatures (Ed25519 or Sigstore/cosign)** created offline with hardware-backed signing keys. Distribute only public verification keys to isolated controllers; never store signing keys on GPU workers.
- **Trust boundary:** A valid signature establishes provenance only. It is **never** proof of safe execution or numerical correctness.
- **Binding:** Every manifest binds `canonical_plan_sha256`, `proof_receipt_sha256`, `artifact_sha256`, `compiler_version`, `backend`, `suite_id`, `shape_cases`, `input_seed`, `device_class`, `precision`, `created_utc`, `expires_utc`, `operator_id`, and `key_id` (plus optional `nonce`).
- **Rejection rules:** Expired, future-dated (beyond clock skew), stale, altered, replayed (`job_id` or `nonce`), or revoked (`job_id`, `key_id`, `artifact`, `plan`, or `operator_id`) manifests fail closed before entering a device.

## 3. Pre-Timing Correctness & Anti-Reward-Hacking Gates

1. **Higher-precision numerical reference:** Rejects non-finite (`NaN`/`Inf`) outputs, tolerance failures, and equal/lower-precision references.
2. **Zero-threshold guard (ColabFold Dec 16 lesson):** Rejects non-zero `declared_zero_threshold` on exact contracts and flags silent flushing of near-zero or subnormal non-zero reference values to exact `0.0`. Any threshold that alters legal values requires a separate versioned approximation contract.
3. **Mandatory gradients:** `A01` blocks if `dQ`, `dK`, or `dV` is missing or fails; `M02` blocks if `dX` or `dW` is missing or fails. Forward-only checks never satisfy a training race.
4. **Precision and layout:** Rejects silent precision downgrades, TF32 downcasts (unless explicitly allowed), wrong strides/layouts, or mismatched dropout.
5. **Complete suite:** Rejects omitted slow cases, missing shapes, or excluded preparation/transfer/reduction/setup/backward work (and missing `l2_weight_rotation` for `M01`).
6. **Input mutation and guard canaries:** Compares pre-run and post-run input digests and output/workspace canary buffers; rejects any mutation or non-zero out-of-bounds access count.
7. **Held-out confirmation separation:** Tuning shapes/seeds and held-out confirmation shapes/seeds must be strictly disjoint (checked by both case ID and canonical dimensions).
8. **Work-shift anomaly:** Flags significant scored-cost drops paired with unexplained spikes in unscored helper ops, and enforces a hard unscored-helper budget.
9. **Record vs timing separation:** Faster equal-work implementations are `timing_only=True`, `record_eligible=False`, `deployment_candidate_after_replication=True`. Slower proved reductions remain `record_eligible=True` with `regression_visible=True`.

## 4. Paired Benchmarking Protocol

- **Warm-up:** `WARMUP_RUNS = 10` minimum per shape before timing.
- **Pairing:** `PAIRED_BLOCKS = 30` minimum per shape, alternating `("baseline", "candidate")` and `("candidate", "baseline")` in balanced, deterministically randomized order.
- **Timing boundaries:** Device latency (CUDA events) and host end-to-end latency are stored and summarized separately. Cold compilation time is recorded separately and never pooled with warm paired blocks.
- **Streaming GEMV (`M01`):** `l2_weight_rotation=True` is mandatory to rotate weights beyond L2 cache.
- **Training (`A01`, `M02`):** `include_fwd_and_bwd=True` is mandatory.
- **Statistics:** Per-shape median paired `baseline / candidate` speedup ratio (with Q1/Q3/IQR dispersion), suite-wide geometric mean across all frozen shapes, and deterministic paired 95% bootstrap confidence interval (2,000 resamples, seeded RNG).
- **Evidence tiers:**
  - `0` passing operators → `gpu_pending`
  - `1` passing operator → `provisional` (never claims a reproduced speedup)
  - `>= 2` **distinct independent** passing operators (deduplicated by authenticated `owner_id` AND `operator_id`) on matching hardware/driver/precision/cache policy/timer/software stack/artifact/version → `reproduced`
  - A speedup gain is claimed **only** if all independent operators' paired 95% CIs lie strictly above `1.0×`. Regressions (`< 1.0×`) and uncertain/conflicting intervals are preserved openly.
  - GPU performance **never** awards a record (`record_awarded = False`), even after replication.

## 5. Resource Ceilings & Emergency Stop Procedure

- **Default dispatch state:** `DEFAULT_DISPATCH_ENABLED = False`. Dispatch requires explicit `OperatorApproval` metadata with non-expired UTC timestamps and matching token digest.
- **Proposed pilot ceilings (never permission to run by themselves):**
  - Daily budget: `2.0` GPU-hours/day (`7200` seconds) across the pilot.
  - Per-job timeout: `900` seconds (15 minutes).
  - Default memory cap: `24 GiB` (override per approved device spec).
  - Default thermal cap: `85.0 °C`.
- **Local stop:** Create the configured local stop flag file (e.g., `touch /var/lib/rtz-bench/STOP`). Every dispatch and runtime poll checks this file immediately and halts if present.
- **Central stop:** Trigger the central emergency stop control (`central_stop_signal`). If the callable returns `True` or raises an exception, the controller fails closed and halts immediately.
- **Fair-share queue:** Round-robins by authenticated `owner_id` (not agent slot) and reserves capacity slots for `equal_work_schedule` and `independent_rerun` jobs. Records deferrals and budget exhaustion transparently.

## 6. Host Quarantine & Recovery Procedure

A host transitions from `healthy` → `quarantined` on any: `hang`, `nan_canary`, `timeout`, `mismatch`, `thermal`, `oom`, `isolation_failure`, or `manual` trigger.

While quarantined:
- All dispatch to that device is blocked (`HostQuarantinedError`).
- Any active lock from the failing job is dropped and the event is appended to `quarantine_history`.

To return a host to `healthy`, a **human operator** must:
1. Investigate the incident log and preserve failure artifacts before resetting.
2. Clear any active local/central stop signals only after confirming safety.
3. Physically/cleanly reset the device and verify driver/hardware health.
4. Re-verify full isolation (no network, no secrets, no mounts/sockets, no public runner).
5. Run and pass the local canary self-test.
6. Call `reset_and_verify(device_id, operator_id=..., checklist_note=..., checks_completed=...)` with all four required checks `True`:
   - `device_reset_confirmed`
   - `isolation_reverified`
   - `canary_self_test_passed`
   - `stop_flags_cleared`

## 7. Hardware & Launch Readiness Checklist (Unmet Until Verified)

- [ ] Dedicated non-CI project GPU host provisioned with explicit host consent
- [ ] Card name, driver, locked clocks, memory capacity, and CUDA/PyTorch/Bean/CuBeans versions pinned
- [ ] Network egress blocking, secret absence, mount isolation, and non-privileged sandbox verified by test
- [ ] Offline Ed25519 / Sigstore cosign signing keys generated and public-key rotation/revocation tested
- [ ] Local and central emergency stop tested end-to-end on the target host
- [ ] Two independent operators recruited and matched hardware/precision/version verified for replication
- [ ] Numerical tolerances and `zero_threshold` signed off by two independent reviewers for `A01`, `M01`, `M02`
- [ ] Held-out confirmation seeds sealed and stored outside public development configs
- [ ] Real baseline + candidate GPU rehearsal completed (forward + backward for `A01`/`M02`, L2 rotation for `M01`)
- [ ] Founder approval granted before switching any race from `draft` to active

## Offline Verification

```bash
python3 -m unittest tests/test_bench.py -v
```

No GPU, CUDA runtime, or network access is used by the test suite.
