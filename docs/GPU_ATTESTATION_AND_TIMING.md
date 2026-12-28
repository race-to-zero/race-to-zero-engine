# GPU Attestation & Elapsed-Time Integrity

> **Contributors provide discoveries. Independent operators establish performance. Everyone can inspect the evidence.**

**Status:** Engineering overview & research reference only. **Zero purchasing, zero paid cloud provisioning, zero external attestation service calls, and zero GPU execution** are authorised by this document.

Standard hardware attestation can strengthen provenance for *who ran what software on what silicon*—it **never** proves physical wall-clock timing integrity and **never** replaces independent multi-operator replication.

---

## 1. Optional hardware-backed attestation technologies

| Technology | Scope | How evidence is checked | Caveats & availability |
|---|---|---|---|
| **NVIDIA Confidential Computing (GPU attestation)** | Supported data-centre GPUs | **SPDM** (Security Protocol and Data Model) exchanges signed device measurements against vendor **RIM** (Reference Integrity Manifest) files, verified locally or via **NRAS** (NVIDIA Remote Attestation Service) | Optional future tier only. Do not call external NRAS endpoints without explicit operator approval. Not available on most consumer GPUs. |
| **Intel TDX** *(Trust Domain Extensions)* | Supported server CPUs / confidential VMs | Hardware-signed quote binding CPU enclave identity, microcode, and VM measurement | Protects host-to-guest confidentiality/integrity for CPU orchestration; does not attest an attached GPU or elapsed wall time on its own. |
| **AMD SEV-SNP** *(Secure Encrypted Virtualisation — Secure Nested Paging)* | Supported EPYC server CPUs / confidential VMs | Signed attestation report binding guest memory integrity, firmware TCB, and launch digest | Same scope as TDX: strengthens VM trust, requires separate GPU attestation + clock/replication controls. |
| **Confidential VMs** | Enclave CPU + attested GPU passthrough | Combines CPU quote (TDX/SEV-SNP) with GPU SPDM/RIM evidence and attested benchmark software digest | Higher operational cost and hardware scarcity; remains strictly optional and outside the zero-paid-cloud pilot. |
| **Consumer GPU fallback** | Typical desktop / workstation GPUs | No full hardware Confidential Computing / SPDM GPU attestation; relies on asymmetric per-operator signing (`hybrid-ed25519-ml-dsa-65` / `Ed25519`), reproducible software manifests, and independent replication | Honest lower attestation tier only. Never label consumer-GPU runs as hardware-attested; require independent matching replication for `reproduced` status. |

---

## 2. Five strictly separate assurance layers

Never merge these five layers into a single "attested benchmark" badge:

| Layer | Question answered | What supports it | What it still does **not** prove |
|---|---|---|---|
| **1. Hardware authentication** | Is the silicon a genuine chip of the claimed class? | Vendor endorsement certificates / SPDM device identity | Firmware state, software run, or timing accuracy |
| **2. Firmware authentication** | Do GPU/CPU firmware & TEE measurements match expected signed versions? | Signed RIM comparison / TCB version checks | Which kernel ran or whether results were manipulated by software bugs |
| **3. Benchmark software authentication** | Was the exact harness, compiler, baseline, and `.sbean` artifact used? | SHA-256 digests, build provenance / Sigstore attestations, offline signatures | That the software actually ran inside an uncompromised environment |
| **4. Execution integrity** | Did the environment isolate instructions and tensors from host tampering during execution? | Confidential VM / TEE memory protection + isolated no-network controller | Accurate elapsed-time measurement, absence of throttling, or physical non-substitution of external clocks |
| **5. Elapsed-time measurement integrity** | Did the reported latency reflect genuine physical execution under steady clocks and full workload boundaries? | Paired randomised blocks, CUDA events + host timer, thermal/clock/power logs, **independent second-operator replication** | Formal mathematical correctness or work-metric record eligibility |

> **Core rule:** *Standard hardware attestation does NOT prove elapsed-time integrity and does NOT bypass independent replication.* Even a genuine confidential GPU can experience host-induced scheduling pauses, power/thermal capping, clock skew, or work shifted outside timed regions.

Recall the mandatory transparency disclaimer: *An authenticated benchmark report proves signature and payload integrity only — never independent proof that the measurement actually occurred.*

---

## 3. Experimental: externally observed computation timing *(outside the pilot)*

> **Strictly experimental research notes — NOT enabled or relied upon in the Race to Zero pilot.**

Attempting to verify GPU speedup purely from outside a remote operator's machine (challenge-response timing over a network) runs into fundamental obstacles:

1. **Network latency & jitter:** Internet round-trip noise easily dwarfs sub-millisecond kernel improvements.
2. **Hardware substitution:** An operator can claim a mid-tier card while serving responses from faster hidden hardware.
3. **Remote delegation:** A claimed device can silently forward requests to an unadvertised cluster or cloud endpoint.
4. **Precomputation & memoisation:** Repeated or predictable challenge seeds can be solved in advance and cached.
5. **Workload amortisation:** Batching multiple challenges or overlapping extra uncharged compute hides true per-call latency.
6. **Clock trust:** Remote timestamps are self-reported; bounding compute from client-side round-trip times only bounds *total* latency, not device execution.
7. **Candidate identity binding:** External timing alone cannot prove the responder executed the exact `.sbean` candidate rather than a hand-tuned proprietary kernel.

Any future experiment in externally observed verification must remain clearly labelled experimental and outside authoritative benchmark claims.

---

## 4. Decentralised GPU verification model (ADR-012)

See [`docs/ADR.md`](ADR.md) (ADR-012) for the full architectural decision covering:

- **10-step independent reconstruction** directly from the `.sbean` artifact (no reliance on operator-supplied binaries).
- **T0–T3 evidence levels** tracked alongside **8 independent evidence flags** (never collapsed into one label).
- **Hardware-config-keyed non-pooled results** (never blend different GPUs, drivers, precisions, or task versions).
- **9-workload calibration** as supplementary drift/sanity evidence only (never proof of honesty).
- **Organisation-level collusion resistance & post-freeze assignment** (distinct organisations required for independent replication).
- **6-stage progressive evaluation funnel** (cheap static/CPU checks before scarce GPU time).
- **Zero purchasing / zero external service activation** until explicit founder and operator approval.

---

## Unpaid participation notice

Participation is unpaid. You cover your own AI use and any computing costs you choose. We offer no payment, reimbursement, prizes, equity, tokens or revenue share. Points have no monetary value. They cannot be sold, transferred or redeemed.
