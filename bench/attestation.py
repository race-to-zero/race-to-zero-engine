# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Race to Zero contributors
"""Modular optional hardware/TEE attestation interface (pure offline CPU verification).

Zero cloud calls, zero NRAS/network requests, zero GPU/CUDA execution.
Hard invariants:
1. Consumer GPUs are first-class participants via ``NullConsumerGPUProvider``
   (reporting ``status="unavailable"`` cleanly).
2. Five independent attestation flags are tracked separately:
   ``hardware_authenticated``, ``firmware_authenticated``,
   ``software_authenticated``, ``execution_integrity``,
   ``elapsed_time_integrity``.
3. Standard hardware attestation **NEVER** sets ``elapsed_time_integrity=True``
   automatically and **NEVER** bypasses independent replication.
"""

from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
import re
from typing import Any, Mapping

_HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
_PRIVATE_KEY_RE = re.compile(r"PRIVATE\s+KEY", re.IGNORECASE)


class AttestationError(ValueError):
    """Raised when an attestation report violates hard invariants or structural checks."""


@dataclass(frozen=True)
class AttestationReport:
    """Five-flag attestation summary. Never bypasses independent replication."""

    provider_kind: str
    status: str  # "unavailable" | "verified_partial" | "invalid"
    hardware_authenticated: bool
    firmware_authenticated: bool
    software_authenticated: bool
    execution_integrity: bool
    elapsed_time_integrity: bool
    bypasses_independent_replication: bool = False
    note: str = ""

    def __post_init__(self) -> None:
        if self.status not in ("unavailable", "verified_partial", "invalid"):
            raise AttestationError(f"Invalid attestation status: {self.status!r}")
        for name in (
            "hardware_authenticated",
            "firmware_authenticated",
            "software_authenticated",
            "execution_integrity",
            "elapsed_time_integrity",
            "bypasses_independent_replication",
        ):
            if type(getattr(self, name)) is not bool:
                raise AttestationError(f"Attestation flag {name!r} must be bool")
        if self.bypasses_independent_replication is not False:
            raise AttestationError(
                "Hardware/TEE attestation must NEVER bypass independent replication"
            )
        if self.provider_kind in (
            "none_consumer_gpu",
            "nvidia_cc_offline",
            "cpu_tee_offline",
        ) and self.elapsed_time_integrity:
            raise AttestationError(
                "Standard hardware attestation NEVER sets elapsed_time_integrity=True automatically"
            )


def _check_no_private_keys(evidence: Mapping[str, Any]) -> None:
    for k, v in evidence.items():
        if isinstance(k, str) and _PRIVATE_KEY_RE.search(k):
            raise AttestationError("Private key material forbidden in attestation evidence")
        if isinstance(v, str) and _PRIVATE_KEY_RE.search(v):
            raise AttestationError("Private key material forbidden in attestation evidence")


class AttestationProvider(ABC):
    """Optional attestation verifier interface (strictly offline)."""

    provider_kind: str

    @abstractmethod
    def verify_evidence(self, evidence: Mapping[str, Any] | None) -> AttestationReport:
        """Verify optional offline attestation evidence and emit 5 independent flags."""


class NullConsumerGPUProvider(AttestationProvider):
    """Default provider for consumer GPUs without CC/TEE attestation hardware."""

    provider_kind = "none_consumer_gpu"

    def verify_evidence(self, evidence: Mapping[str, Any] | None = None) -> AttestationReport:
        if evidence is not None and isinstance(evidence, Mapping):
            _check_no_private_keys(evidence)
        return AttestationReport(
            provider_kind=self.provider_kind,
            status="unavailable",
            hardware_authenticated=False,
            firmware_authenticated=False,
            software_authenticated=False,
            execution_integrity=False,
            elapsed_time_integrity=False,
            bypasses_independent_replication=False,
            note="Consumer GPU path: attestation unavailable; rely on independent replication.",
        )


class NvidiaCCAttestationVerifier(AttestationProvider):
    """Offline structural verifier ONLY for NVIDIA Confidential Computing claims.

    Performs ZERO NRAS, cloud, or network calls.
    """

    provider_kind = "nvidia_cc_offline"

    def verify_evidence(self, evidence: Mapping[str, Any] | None) -> AttestationReport:
        if evidence is None:
            return AttestationReport(
                provider_kind=self.provider_kind,
                status="unavailable",
                hardware_authenticated=False,
                firmware_authenticated=False,
                software_authenticated=False,
                execution_integrity=False,
                elapsed_time_integrity=False,
                note="No NVIDIA CC evidence supplied.",
            )
        if not isinstance(evidence, Mapping):
            raise AttestationError("NVIDIA CC evidence must be a mapping")
        _check_no_private_keys(evidence)

        required_fields = (
            "evidence_format",
            "nonce",
            "gpu_arch",
            "driver_measurement_sha256",
            "vbios_measurement_sha256",
            "cc_mode_enabled",
            "offline_signature_verified",
        )
        missing = [f for f in required_fields if f not in evidence]
        if missing or evidence.get("evidence_format") != "nvidia_cc_offline_claims_v1":
            return AttestationReport(
                provider_kind=self.provider_kind,
                status="invalid",
                hardware_authenticated=False,
                firmware_authenticated=False,
                software_authenticated=False,
                execution_integrity=False,
                elapsed_time_integrity=False,
                note=f"Invalid NVIDIA CC offline evidence structure (missing={missing}).",
            )

        driver_ok = isinstance(evidence["driver_measurement_sha256"], str) and bool(
            _HEX64_RE.match(evidence["driver_measurement_sha256"])
        )
        vbios_ok = isinstance(evidence["vbios_measurement_sha256"], str) and bool(
            _HEX64_RE.match(evidence["vbios_measurement_sha256"])
        )
        nonce_ok = isinstance(evidence["nonce"], str) and len(evidence["nonce"]) >= 16
        sig_ok = evidence["offline_signature_verified"] is True
        cc_ok = evidence["cc_mode_enabled"] is True
        sw_ok = evidence.get("software_measurement_verified") is True

        if not (driver_ok and vbios_ok and nonce_ok and sig_ok):
            return AttestationReport(
                provider_kind=self.provider_kind,
                status="invalid",
                hardware_authenticated=False,
                firmware_authenticated=False,
                software_authenticated=False,
                execution_integrity=False,
                elapsed_time_integrity=False,
                note="NVIDIA CC offline claim verification failed structural/signature checks.",
            )

        return AttestationReport(
            provider_kind=self.provider_kind,
            status="verified_partial",
            hardware_authenticated=True,
            firmware_authenticated=True,
            software_authenticated=sw_ok,
            execution_integrity=cc_ok,
            elapsed_time_integrity=False,  # Hard invariant: NEVER auto-True.
            bypasses_independent_replication=False,
            note=(
                "OFFLINE STRUCTURAL VERIFICATION ONLY — no live NRAS/cloud calls; "
                "elapsed_time_integrity remains False; independent replication still required."
            ),
        )


class ConfidentialVMProvider(AttestationProvider):
    """Offline verifier stub for CPU TEE claims (Intel TDX / AMD SEV-SNP)."""

    provider_kind = "cpu_tee_offline"
    SUPPORTED_TEE_TYPES: frozenset[str] = frozenset({"intel_tdx", "amd_sev_snp"})

    def verify_evidence(self, evidence: Mapping[str, Any] | None) -> AttestationReport:
        if evidence is None:
            return AttestationReport(
                provider_kind=self.provider_kind,
                status="unavailable",
                hardware_authenticated=False,
                firmware_authenticated=False,
                software_authenticated=False,
                execution_integrity=False,
                elapsed_time_integrity=False,
                note="No Confidential VM evidence supplied.",
            )
        if not isinstance(evidence, Mapping):
            raise AttestationError("Confidential VM evidence must be a mapping")
        _check_no_private_keys(evidence)

        tee_type = evidence.get("tee_type")
        meas = evidence.get("measurement_sha256")
        sw_digest = evidence.get("host_software_digest_sha256")
        nonce = evidence.get("report_data_nonce")
        sig_ok = evidence.get("signature_verified_offline") is True
        fw_ok = type(evidence.get("firmware_svn")) is int and evidence["firmware_svn"] >= 1

        if (
            tee_type not in self.SUPPORTED_TEE_TYPES
            or not isinstance(meas, str)
            or not _HEX64_RE.match(meas)
            or not isinstance(nonce, str)
            or len(nonce) < 16
            or not sig_ok
        ):
            return AttestationReport(
                provider_kind=self.provider_kind,
                status="invalid",
                hardware_authenticated=False,
                firmware_authenticated=False,
                software_authenticated=False,
                execution_integrity=False,
                elapsed_time_integrity=False,
                note="Invalid CPU TEE offline claim structure.",
            )

        sw_ok = isinstance(sw_digest, str) and bool(_HEX64_RE.match(sw_digest))
        return AttestationReport(
            provider_kind=self.provider_kind,
            status="verified_partial",
            hardware_authenticated=True,
            firmware_authenticated=fw_ok,
            software_authenticated=sw_ok,
            execution_integrity=True,
            elapsed_time_integrity=False,  # Hard invariant: NEVER auto-True.
            bypasses_independent_replication=False,
            note=(
                f"OFFLINE {tee_type.upper()} STRUCTURAL STUB ONLY — "
                "elapsed_time_integrity remains False; independent replication still required."
            ),
        )
