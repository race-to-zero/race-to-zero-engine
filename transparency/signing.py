# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""OpenSSL 3 Ed25519, NIST FIPS 204 ML-DSA-65, and hybrid signing/verification.

Supported signature algorithms (zero custom cryptography — system OpenSSL 3 CLI only):
- `"Ed25519"` (classical universal fallback; passes `-rawin`)
- `"ML-DSA-65"` (NIST FIPS 204 post-quantum, requires OpenSSL >= 3.5; NO `-rawin`)
- `"hybrid-ed25519-ml-dsa-65"` (recommended default when OpenSSL >= 3.5: signs with
  BOTH an Ed25519 key and an ML-DSA-65 key; verification requires BOTH to pass)

Note: NIST FIPS 203 `ML-KEM` is a key encapsulation mechanism, NOT a digital
signature algorithm, and is never used here.

ZERO private keys are ever committed or accepted in `keyring.json`.
"""

from __future__ import annotations

import base64
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path
from typing import Any

from . import BENCHMARK_INTEGRITY_DISCLAIMER
from .cas import (
    CASError,
    canonical_json_bytes,
    parse_strict_json_bytes,
    sha256_bytes,
    validate_discovery_id,
    validate_sha256_hex,
    validate_timestamp_utc,
)

KEYRING_SCHEMA_VERSION = "rtz-keyring-v1"
VERIFICATION_RECEIPT_VERSION = "rtz-verification-receipt-v1"
BENCHMARK_RECEIPT_VERSION = "rtz-benchmark-receipt-v1"

ALG_ED25519 = "Ed25519"
ALG_ML_DSA_65 = "ML-DSA-65"
ALG_HYBRID = "hybrid-ed25519-ml-dsa-65"
RECOMMENDED_ALGORITHM = ALG_HYBRID

ALLOWED_KEY_ALGORITHMS: frozenset[str] = frozenset({ALG_ED25519, ALG_ML_DSA_65})
ALLOWED_SIGNATURE_ALGORITHMS: frozenset[str] = frozenset({
    ALG_ED25519,
    ALG_ML_DSA_65,
    ALG_HYBRID,
})

ML_DSA_65_REQUIRED_MSG = "OpenSSL >= 3.5 required to verify NIST FIPS 204 ML-DSA-65"

_ED25519_SIG_BYTES = 64
_ML_DSA_65_SIG_BYTES = 3309

ALLOWED_ROLES: frozenset[str] = frozenset({
    "verifier",
    "benchmark_operator",
    "checkpoint_signer",
})
ALLOWED_KEY_STATUSES: frozenset[str] = frozenset({"active", "revoked"})
ALLOWED_BENCHMARK_STATUSES: frozenset[str] = frozenset({
    "provisional",
    "reproduced",
    "failed",
    "pending",
})

_PRIVATE_KEY_RE = re.compile(r"PRIVATE\s+KEY", re.IGNORECASE)
_PUBLIC_KEY_HEADER = "-----BEGIN PUBLIC KEY-----"
_PUBLIC_KEY_FOOTER = "-----END PUBLIC KEY-----"
_KEY_ID_RE = re.compile(r"^[A-Za-z0-9._:@-]{1,64}$")
_RECEIPT_DOMAIN = b"rtz-receipt-v1\n"

_ALG_ALIASES: dict[str, str] = {
    "Ed25519": ALG_ED25519,
    "ed25519": ALG_ED25519,
    "ED25519": ALG_ED25519,
    "ML-DSA-65": ALG_ML_DSA_65,
    "ml-dsa-65": ALG_ML_DSA_65,
    "MLDSA65": ALG_ML_DSA_65,
    "hybrid-ed25519-ml-dsa-65": ALG_HYBRID,
}


class SigningError(ValueError):
    """Raised on key validation, algorithm availability, role/revocation, or signing failures."""


def normalize_algorithm(alg: Any) -> str:
    """Normalize supported key/signature algorithm identifiers to canonical names."""
    if type(alg) is not str or alg not in _ALG_ALIASES:
        raise SigningError(
            f"Unsupported signature algorithm {alg!r}; "
            f"allowed: {sorted(ALLOWED_SIGNATURE_ALGORITHMS)}."
        )
    return _ALG_ALIASES[alg]


def find_openssl_binary() -> str:
    """Locate system OpenSSL 3 binary."""
    found = shutil.which("openssl")
    if found:
        return found
    fallback = Path("/home/hilbert/miniconda3/envs/racetozero/bin/openssl")
    if fallback.is_file():
        return str(fallback)
    raise FileNotFoundError("Could not locate 'openssl' binary.")


def detect_supported_algorithms() -> dict[str, bool]:
    """Probe `openssl list -signature-algorithms` for Ed25519 and NIST FIPS 204 ML-DSA-65."""
    try:
        ossl = find_openssl_binary()
        proc = subprocess.run(
            [ossl, "list", "-signature-algorithms"],
            capture_output=True,
            text=True,
            timeout=10,
            check=False,
        )
    except (FileNotFoundError, subprocess.TimeoutExpired, OSError):
        return {ALG_ED25519: False, ALG_ML_DSA_65: False, ALG_HYBRID: False}

    if proc.returncode != 0:
        return {ALG_ED25519: False, ALG_ML_DSA_65: False, ALG_HYBRID: False}

    text = proc.stdout.upper()
    has_ed25519 = bool(re.search(r"\bED25519\b", text))
    has_mldsa65 = bool(re.search(r"\bML-DSA-65\b|\bMLDSA65\b", text))
    return {
        ALG_ED25519: has_ed25519,
        ALG_ML_DSA_65: has_mldsa65,
        ALG_HYBRID: has_ed25519 and has_mldsa65,
    }


def supports_ml_dsa_65() -> bool:
    """Return True iff local OpenSSL supports NIST FIPS 204 `ML-DSA-65`."""
    return bool(detect_supported_algorithms().get(ALG_ML_DSA_65, False))


def assert_no_private_key_material(text: str, source: str = "<input>") -> None:
    """Fail closed if any PEM private key marker appears."""
    if _PRIVATE_KEY_RE.search(text):
        raise SigningError(
            f"Private key material forbidden in {source}; only public keys are allowed."
        )


def _write_private_file(path: Path, data: bytes) -> None:
    fd = os.open(str(path), os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
    with os.fdopen(fd, "wb") as fh:
        fh.write(data)
        fh.flush()


def generate_keypair(
    out_dir: Path,
    key_id: str,
    algorithm: str = ALG_ED25519,
) -> tuple[Path, Path]:
    """Generate an `Ed25519` or `ML-DSA-65` keypair (private key mode `0600`).

    Intended strictly for ephemeral tests or offline founder provisioning.
    Never commit generated private keys to any repository.
    """
    if type(key_id) is not str or not _KEY_ID_RE.match(key_id):
        raise SigningError(f"Invalid key_id: {key_id!r}")
    alg = normalize_algorithm(algorithm)
    if alg not in ALLOWED_KEY_ALGORITHMS:
        raise SigningError(
            f"Key generation requires single key algorithm ({sorted(ALLOWED_KEY_ALGORITHMS)}), got {alg!r}."
        )
    if alg == ALG_ML_DSA_65 and not supports_ml_dsa_65():
        raise SigningError(ML_DSA_65_REQUIRED_MSG)

    out_dir = Path(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    ossl = find_openssl_binary()
    priv_path = out_dir / f"{key_id}.private.pem"
    pub_path = out_dir / f"{key_id}.public.pem"

    ossl_alg = "ED25519" if alg == ALG_ED25519 else "ML-DSA-65"
    proc_gen = subprocess.run(
        [ossl, "genpkey", "-algorithm", ossl_alg, "-out", str(priv_path)],
        capture_output=True,
        text=True,
        timeout=15,
        check=False,
    )
    if proc_gen.returncode != 0:
        raise SigningError(f"openssl genpkey ({ossl_alg}) failed: {proc_gen.stderr.strip()}")
    os.chmod(priv_path, 0o600)

    proc_pub = subprocess.run(
        [ossl, "pkey", "-in", str(priv_path), "-pubout", "-out", str(pub_path)],
        capture_output=True,
        text=True,
        timeout=15,
        check=False,
    )
    if proc_pub.returncode != 0:
        if priv_path.exists():
            priv_path.unlink()
        raise SigningError(f"openssl pkey -pubout failed: {proc_pub.stderr.strip()}")
    os.chmod(pub_path, 0o644)
    return priv_path, pub_path


def generate_ed25519_keypair(out_dir: Path, key_id: str) -> tuple[Path, Path]:
    """Generate an Ed25519 keypair in `out_dir` (private key mode `0600`)."""
    return generate_keypair(out_dir, key_id, algorithm=ALG_ED25519)


def generate_ml_dsa_65_keypair(out_dir: Path, key_id: str) -> tuple[Path, Path]:
    """Generate a NIST FIPS 204 ML-DSA-65 keypair in `out_dir` (private key mode `0600`)."""
    return generate_keypair(out_dir, key_id, algorithm=ALG_ML_DSA_65)


def sign_bytes(
    message: bytes,
    private_key_path: Path,
    algorithm: str = ALG_ED25519,
) -> bytes:
    """Sign raw `message` bytes via OpenSSL 3 (`Ed25519` uses `-rawin`; `ML-DSA-65` does not)."""
    if not isinstance(message, (bytes, bytearray)):
        raise SigningError("Message must be bytes.")
    alg = normalize_algorithm(algorithm)
    if alg not in ALLOWED_KEY_ALGORITHMS:
        raise SigningError(
            f"sign_bytes requires single key algorithm ({sorted(ALLOWED_KEY_ALGORITHMS)}), got {alg!r}."
        )
    if alg == ALG_ML_DSA_65 and not supports_ml_dsa_65():
        raise SigningError(ML_DSA_65_REQUIRED_MSG)

    priv_path = Path(private_key_path)
    if not priv_path.is_file():
        raise SigningError(f"Private key not found: {priv_path}")
    ossl = find_openssl_binary()

    with tempfile.TemporaryDirectory(prefix="rtz_sign_") as td:
        tmp = Path(td)
        msg_path = tmp / "msg.bin"
        sig_path = tmp / "sig.bin"
        _write_private_file(msg_path, bytes(message))
        cmd = [ossl, "pkeyutl", "-sign", "-inkey", str(priv_path)]
        if alg == ALG_ED25519:
            cmd.append("-rawin")
        cmd.extend(["-in", str(msg_path), "-out", str(sig_path)])
        proc = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            timeout=15,
            check=False,
        )
        if proc.returncode != 0:
            raise SigningError(f"openssl sign ({alg}) failed: {proc.stderr.strip()}")
        sig = sig_path.read_bytes()

    expected_len = _ED25519_SIG_BYTES if alg == ALG_ED25519 else _ML_DSA_65_SIG_BYTES
    if len(sig) != expected_len:
        raise SigningError(f"Unexpected {alg} signature length: {len(sig)} (expected {expected_len})")
    return sig


def verify_signature(
    message: bytes,
    signature: bytes,
    public_key: Path | str,
    algorithm: str = ALG_ED25519,
) -> bool:
    """Verify an `Ed25519` or `ML-DSA-65` signature via OpenSSL 3.

    Fails closed by raising `SigningError(ML_DSA_65_REQUIRED_MSG)` if `algorithm`
    is `ML-DSA-65` and the local OpenSSL lacks ML-DSA-65 support.
    """
    alg = normalize_algorithm(algorithm)
    if alg not in ALLOWED_KEY_ALGORITHMS:
        raise SigningError(
            f"verify_signature requires single key algorithm ({sorted(ALLOWED_KEY_ALGORITHMS)}), got {alg!r}."
        )
    if alg == ALG_ML_DSA_65 and not supports_ml_dsa_65():
        raise SigningError(ML_DSA_65_REQUIRED_MSG)

    if not isinstance(message, (bytes, bytearray)) or not isinstance(signature, (bytes, bytearray)):
        return False
    expected_len = _ED25519_SIG_BYTES if alg == ALG_ED25519 else _ML_DSA_65_SIG_BYTES
    if len(signature) != expected_len:
        return False

    ossl = find_openssl_binary()
    with tempfile.TemporaryDirectory(prefix="rtz_verify_") as td:
        tmp = Path(td)
        if isinstance(public_key, Path):
            if not public_key.is_file():
                return False
            pub_text = public_key.read_text(encoding="utf-8")
            assert_no_private_key_material(pub_text, str(public_key))
            pub_path = public_key
        elif isinstance(public_key, str):
            assert_no_private_key_material(public_key, "public_key PEM")
            if _PUBLIC_KEY_HEADER not in public_key or _PUBLIC_KEY_FOOTER not in public_key:
                return False
            pub_path = tmp / "pub.pem"
            _write_private_file(pub_path, public_key.encode("utf-8"))
        else:
            return False

        msg_path = tmp / "msg.bin"
        sig_path = tmp / "sig.bin"
        _write_private_file(msg_path, bytes(message))
        _write_private_file(sig_path, bytes(signature))
        cmd = [ossl, "pkeyutl", "-verify", "-pubin", "-inkey", str(pub_path)]
        if alg == ALG_ED25519:
            cmd.append("-rawin")
        cmd.extend(["-in", str(msg_path), "-sigfile", str(sig_path)])
        proc = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            timeout=15,
            check=False,
        )
        return proc.returncode == 0 and "Signature Verified Successfully" in proc.stdout


def load_keyring(path: Path) -> dict[str, Any]:
    """Load and strictly validate public keyring JSON (rejecting private keys)."""
    keyring_path = Path(path)
    if not keyring_path.is_file():
        raise FileNotFoundError(f"Keyring not found: {keyring_path}")
    raw = keyring_path.read_bytes()
    raw_text = raw.decode("utf-8")
    assert_no_private_key_material(raw_text, str(keyring_path))

    try:
        data = parse_strict_json_bytes(raw)
    except CASError as exc:
        raise SigningError(f"Invalid keyring JSON: {exc}") from exc

    if not isinstance(data, dict):
        raise SigningError("Keyring must be a JSON object.")
    if data.get("schema_version") != KEYRING_SCHEMA_VERSION:
        raise SigningError(
            f"Unsupported keyring schema_version {data.get('schema_version')!r}; "
            f"expected {KEYRING_SCHEMA_VERSION!r}."
        )
    keys = data.get("keys")
    if not isinstance(keys, list):
        raise SigningError("Keyring 'keys' must be a list.")

    seen_ids: set[str] = set()
    for i, entry in enumerate(keys):
        if not isinstance(entry, dict):
            raise SigningError(f"keyring.keys[{i}] must be an object.")
        key_id = entry.get("key_id")
        if type(key_id) is not str or not _KEY_ID_RE.match(key_id):
            raise SigningError(f"keyring.keys[{i}].key_id invalid: {key_id!r}.")
        if key_id in seen_ids:
            raise SigningError(f"Duplicate key_id in keyring: {key_id!r}.")
        seen_ids.add(key_id)

        alg = normalize_algorithm(entry.get("algorithm"))
        if alg not in ALLOWED_KEY_ALGORITHMS:
            raise SigningError(
                f"keyring.keys[{i}] algorithm must be one of {sorted(ALLOWED_KEY_ALGORITHMS)}, "
                f"got {entry.get('algorithm')!r}."
            )

        roles = entry.get("roles")
        if (
            not isinstance(roles, list)
            or not roles
            or not all(type(r) is str and r in ALLOWED_ROLES for r in roles)
        ):
            raise SigningError(
                f"keyring.keys[{i}].roles must be non-empty subset of {sorted(ALLOWED_ROLES)}."
            )

        pem = entry.get("public_key_pem")
        if type(pem) is not str:
            raise SigningError(f"keyring.keys[{i}].public_key_pem must be a string.")
        assert_no_private_key_material(pem, f"keyring.keys[{i}].public_key_pem")
        if _PUBLIC_KEY_HEADER not in pem or _PUBLIC_KEY_FOOTER not in pem:
            raise SigningError(f"keyring.keys[{i}].public_key_pem missing PUBLIC KEY block.")

        status = entry.get("status")
        if status not in ALLOWED_KEY_STATUSES:
            raise SigningError(
                f"keyring.keys[{i}].status must be in {sorted(ALLOWED_KEY_STATUSES)}."
            )
        revoked_at = entry.get("revoked_at_utc")
        if revoked_at is not None:
            validate_timestamp_utc(revoked_at, f"keyring.keys[{i}].revoked_at_utc")

    return data


def resolve_signing_key(
    keyring: dict[str, Any],
    key_id: str,
    required_role: str,
) -> dict[str, Any]:
    """Resolve an active, unrevoked public key authorized for `required_role`."""
    if required_role not in ALLOWED_ROLES:
        raise SigningError(f"Unknown required role: {required_role!r}.")
    for entry in keyring.get("keys", []):
        if entry.get("key_id") == key_id:
            if entry.get("status") != "active" or entry.get("revoked_at_utc") is not None:
                revoked_at = entry.get("revoked_at_utc") or "unspecified"
                raise SigningError(f"Key '{key_id}' is revoked (revoked_at_utc={revoked_at}).")
            if required_role not in entry.get("roles", []):
                raise SigningError(
                    f"Key '{key_id}' is not authorized for role '{required_role}' "
                    f"(roles={entry.get('roles')})."
                )
            return entry
    raise SigningError(f"Unknown key_id '{key_id}' not present in keyring.")


def build_verification_receipt(
    *,
    discovery_id: str,
    race_id: str,
    spec_version: int,
    spec_sha256: str,
    source_kind: str,
    source_sha256: str,
    proof_engine: str,
    accepted: bool,
    cost: int | None,
    theorem: str | None,
    axioms: list[str],
    lean_version: str,
    assumptions: list[str],
    verifier_key_id: str,
    timestamp_utc: str,
    canonical_plan_sha256: str | None = None,
) -> dict[str, Any]:
    """Build a verification receipt (mathematical correctness dimension only)."""
    validate_discovery_id(discovery_id)
    validate_sha256_hex(spec_sha256, "spec_sha256")
    validate_sha256_hex(source_sha256, "source_sha256")
    if canonical_plan_sha256 is not None:
        validate_sha256_hex(canonical_plan_sha256, "canonical_plan_sha256")
    validate_timestamp_utc(timestamp_utc)
    if type(accepted) is not bool:
        raise SigningError("accepted must be a boolean.")
    if accepted and (type(cost) is not int or cost < 0):
        raise SigningError("Accepted verification receipt requires non-negative integer cost.")
    if type(spec_version) is not int or spec_version < 1:
        raise SigningError("spec_version must be an integer >= 1.")

    return {
        "receipt_version": VERIFICATION_RECEIPT_VERSION,
        "dimension": "mathematical_correctness",
        "discovery_id": discovery_id,
        "race_id": race_id,
        "spec_version": spec_version,
        "spec_sha256": spec_sha256,
        "source_kind": source_kind,
        "source_sha256": source_sha256,
        "canonical_plan_sha256": canonical_plan_sha256,
        "proof_engine": proof_engine,
        "lean_version": lean_version,
        "accepted": accepted,
        "cost": cost,
        "theorem": theorem,
        "axioms": sorted(set(axioms)),
        "assumptions": list(assumptions),
        "verifier_key_id": verifier_key_id,
        "timestamp_utc": timestamp_utc,
    }


def build_benchmark_receipt(
    *,
    discovery_id: str,
    race_id: str,
    spec_version: int,
    spec_sha256: str,
    source_sha256: str,
    operator_id: str,
    hardware_class: str,
    precision: str,
    workload_suite: str,
    includes_backward: bool,
    metrics: dict[str, Any],
    status: str,
    operator_key_id: str,
    timestamp_utc: str,
) -> dict[str, Any]:
    """Build a benchmark receipt (empirical GPU performance dimension only).

    Always embeds the mandatory verbatim `BENCHMARK_INTEGRITY_DISCLAIMER`.
    """
    validate_discovery_id(discovery_id)
    validate_sha256_hex(spec_sha256, "spec_sha256")
    validate_sha256_hex(source_sha256, "source_sha256")
    validate_timestamp_utc(timestamp_utc)
    if status not in ALLOWED_BENCHMARK_STATUSES:
        raise SigningError(
            f"Invalid benchmark status {status!r}; allowed: {sorted(ALLOWED_BENCHMARK_STATUSES)}."
        )
    if type(spec_version) is not int or spec_version < 1:
        raise SigningError("spec_version must be an integer >= 1.")
    if type(includes_backward) is not bool:
        raise SigningError("includes_backward must be a boolean.")
    if not isinstance(metrics, dict):
        raise SigningError("metrics must be a dict.")

    return {
        "receipt_version": BENCHMARK_RECEIPT_VERSION,
        "dimension": "empirical_gpu_performance",
        "discovery_id": discovery_id,
        "race_id": race_id,
        "spec_version": spec_version,
        "spec_sha256": spec_sha256,
        "source_sha256": source_sha256,
        "operator_id": operator_id,
        "hardware_class": hardware_class,
        "precision": precision,
        "workload_suite": workload_suite,
        "includes_backward": includes_backward,
        "metrics": metrics,
        "status": status,
        "disclaimer": BENCHMARK_INTEGRITY_DISCLAIMER,
        "operator_key_id": operator_key_id,
        "timestamp_utc": timestamp_utc,
    }


def _receipt_signing_payload(receipt: dict[str, Any]) -> bytes:
    body = {k: v for k, v in receipt.items() if k != "signature"}
    return _RECEIPT_DOMAIN + canonical_json_bytes(body)


def sign_receipt(
    receipt: dict[str, Any],
    private_key_path: Path,
    key_id: str,
    *,
    algorithm: str = ALG_ED25519,
    pq_private_key_path: Path | None = None,
    pq_key_id: str | None = None,
) -> dict[str, Any]:
    """Attach a domain-separated `Ed25519`, `ML-DSA-65`, or hybrid signature block."""
    if type(key_id) is not str or not _KEY_ID_RE.match(key_id):
        raise SigningError(f"Invalid key_id: {key_id!r}")
    if receipt.get("receipt_version") == BENCHMARK_RECEIPT_VERSION:
        if receipt.get("disclaimer") != BENCHMARK_INTEGRITY_DISCLAIMER:
            raise SigningError("Benchmark receipt missing exact mandatory integrity disclaimer.")

    alg = normalize_algorithm(algorithm)
    payload = _receipt_signing_payload(receipt)
    payload_digest = sha256_bytes(payload)

    signed = dict(receipt)
    if alg == ALG_HYBRID:
        if pq_private_key_path is None or type(pq_key_id) is not str or not _KEY_ID_RE.match(pq_key_id):
            raise SigningError(
                "Hybrid signing requires both Ed25519 (private_key_path, key_id) "
                "and ML-DSA-65 (pq_private_key_path, pq_key_id)."
            )
        ed_sig = sign_bytes(payload, private_key_path, algorithm=ALG_ED25519)
        pq_sig = sign_bytes(payload, pq_private_key_path, algorithm=ALG_ML_DSA_65)
        signed["signature"] = {
            "algorithm": ALG_HYBRID,
            "payload_sha256": payload_digest,
            "signatures": [
                {
                    "algorithm": ALG_ED25519,
                    "key_id": key_id,
                    "sig_b64": base64.b64encode(ed_sig).decode("ascii"),
                },
                {
                    "algorithm": ALG_ML_DSA_65,
                    "key_id": pq_key_id,
                    "sig_b64": base64.b64encode(pq_sig).decode("ascii"),
                },
            ],
        }
        return signed

    sig = sign_bytes(payload, private_key_path, algorithm=alg)
    signed["signature"] = {
        "algorithm": alg,
        "key_id": key_id,
        "payload_sha256": payload_digest,
        "sig_b64": base64.b64encode(sig).decode("ascii"),
    }
    return signed


def _verify_one_sig_entry(
    payload: bytes,
    algorithm: str,
    key_id: Any,
    sig_b64: Any,
    keyring: dict[str, Any],
    required_role: str,
) -> tuple[bool, str | None]:
    if type(key_id) is not str or not key_id:
        return False, "Signature entry missing key_id."
    if type(sig_b64) is not str:
        return False, "Signature entry missing sig_b64."
    try:
        alg = normalize_algorithm(algorithm)
    except SigningError as exc:
        return False, str(exc)
    if alg not in ALLOWED_KEY_ALGORITHMS:
        return False, f"Unexpected inner signature algorithm: {alg!r}."

    # Fail closed immediately on older OpenSSL lacking ML-DSA-65.
    if alg == ALG_ML_DSA_65 and not supports_ml_dsa_65():
        return False, ML_DSA_65_REQUIRED_MSG

    try:
        key_entry = resolve_signing_key(keyring, key_id, required_role)
    except SigningError as exc:
        return False, str(exc)

    key_alg = normalize_algorithm(key_entry["algorithm"])
    if key_alg != alg:
        return False, f"Key '{key_id}' algorithm '{key_alg}' does not match signature algorithm '{alg}'."

    try:
        sig_bytes = base64.b64decode(sig_b64.encode("ascii"), validate=True)
    except Exception:
        return False, f"Signature sig_b64 for key '{key_id}' is not valid base64."

    try:
        valid = verify_signature(payload, sig_bytes, key_entry["public_key_pem"], algorithm=alg)
    except SigningError as exc:
        return False, str(exc)

    if not valid:
        return False, f"{alg} signature verification failed for key '{key_id}'."
    return True, None


def verify_receipt_signature(
    receipt: dict[str, Any],
    keyring: dict[str, Any],
    required_role: str,
) -> tuple[bool, str | None]:
    """Verify receipt signature(s), active key status, role, algorithm, and disclaimer.

    For `hybrid-ed25519-ml-dsa-65`, BOTH the Ed25519 signature and the NIST
    FIPS 204 ML-DSA-65 signature MUST verify. On OpenSSL < 3.5, any ML-DSA-65 or
    hybrid signature fails closed with `ML_DSA_65_REQUIRED_MSG`.
    """
    if not isinstance(receipt, dict):
        return False, "Receipt must be a JSON object."

    if receipt.get("receipt_version") == BENCHMARK_RECEIPT_VERSION:
        if receipt.get("disclaimer") != BENCHMARK_INTEGRITY_DISCLAIMER:
            return False, "Benchmark receipt missing exact mandatory integrity disclaimer."

    sig_block = receipt.get("signature")
    if not isinstance(sig_block, dict):
        return False, "Receipt has no signature block."

    try:
        alg = normalize_algorithm(sig_block.get("algorithm"))
    except SigningError as exc:
        return False, str(exc)

    payload = _receipt_signing_payload(receipt)
    expected_digest = sig_block.get("payload_sha256")
    if expected_digest is not None and expected_digest != sha256_bytes(payload):
        return False, "Signature payload_sha256 does not match receipt body."

    if alg == ALG_HYBRID:
        if not supports_ml_dsa_65():
            return False, ML_DSA_65_REQUIRED_MSG
        entries = sig_block.get("signatures")
        if not isinstance(entries, list) or len(entries) != 2:
            return False, "Hybrid signature block must contain exactly 2 signatures (Ed25519 and ML-DSA-65)."
        seen_algs: set[str] = set()
        signer_ids: set[str] = set()
        for entry in entries:
            if not isinstance(entry, dict):
                return False, "Hybrid signature entry must be an object."
            try:
                e_alg = normalize_algorithm(entry.get("algorithm"))
            except SigningError as exc:
                return False, str(exc)
            if e_alg in seen_algs or e_alg not in ALLOWED_KEY_ALGORITHMS:
                return False, "Hybrid signature must include exactly one Ed25519 and one ML-DSA-65 signature."
            seen_algs.add(e_alg)
            ok, err = _verify_one_sig_entry(
                payload,
                e_alg,
                entry.get("key_id"),
                entry.get("sig_b64"),
                keyring,
                required_role,
            )
            if not ok:
                return False, err
            signer_ids.add(entry["key_id"])

        if seen_algs != ALLOWED_KEY_ALGORITHMS:
            return False, "Hybrid signature must include both Ed25519 and ML-DSA-65."
        if required_role == "verifier" and receipt.get("verifier_key_id") not in (None, *signer_ids):
            return False, "Hybrid signer key_ids do not match verifier_key_id."
        if required_role == "benchmark_operator" and receipt.get("operator_key_id") not in (None, *signer_ids):
            return False, "Hybrid signer key_ids do not match operator_key_id."
        return True, None

    key_id = sig_block.get("key_id")
    if required_role == "verifier" and receipt.get("verifier_key_id") not in (None, key_id):
        return False, f"Signature key_id '{key_id}' does not match verifier_key_id."
    if required_role == "benchmark_operator" and receipt.get("operator_key_id") not in (None, key_id):
        return False, f"Signature key_id '{key_id}' does not match operator_key_id."

    return _verify_one_sig_entry(
        payload,
        alg,
        key_id,
        sig_block.get("sig_b64"),
        keyring,
        required_role,
    )
