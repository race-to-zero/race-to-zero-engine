# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Public Cryptographic Transparency Layer for Race to Zero.

Overarching principle: "Don't trust us. Verify every discovery yourself."

This package uses content-addressed SHA-256 records, an append-only hash-linked
JSONL event log with RFC 6962-style Merkle trees, Ed25519 signatures via system
OpenSSL 3, and C2SP tlog-checkpoint files. There is zero blockchain,
cryptocurrency, token, or wallet machinery anywhere in this package.
"""

from __future__ import annotations

TRANSPARENCY_ORIGIN = "race-to-zero.github.io/transparency/v1"
BENCHMARK_INTEGRITY_DISCLAIMER = (
    "An authenticated benchmark report proves signature and payload integrity "
    "only — never independent proof that the measurement actually occurred."
)

__all__ = [
    "TRANSPARENCY_ORIGIN",
    "BENCHMARK_INTEGRITY_DISCLAIMER",
]
