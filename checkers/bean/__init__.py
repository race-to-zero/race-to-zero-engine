# SPDX-License-Identifier: Apache-2.0
"""Pinned Bean adapter, Safe Bean (.sbean v1) validator, and strict verification gate."""

from __future__ import annotations

import importlib
from typing import Any

_EXPORTS: dict[str, str] = {
    # checkers.bean.adapter
    "ADAPTER_SCHEMA_VERSION": "adapter",
    "ALLOWED_TEMPLATES": "adapter",
    "FORBIDDEN_EXTENSIONS": "adapter",
    "AdapterLimits": "adapter",
    "AdapterRejectionError": "adapter",
    "BeanStrictResult": "adapter",
    "LoweredPlan": "adapter",
    "canonical_json_bytes": "adapter",
    "load_upstream_pins": "adapter",
    "lower_plan": "adapter",
    "parse_bounded_json": "adapter",
    "probe_host_toolchain": "adapter",
    "sha256_hex": "adapter",
    "validate_raw_upload_name": "adapter",
    "validate_sbean_submission": "adapter",
    "verify_with_bean_strict": "adapter",
    # checkers.bean.sbean
    "ALLOWED_BEAN_AST_NODES": "sbean",
    "DEFAULT_BEAN_LEAN_CACHE_DIR": "sbean",
    "EXPLICITLY_REJECTED_BEAN_AST_NODES": "sbean",
    "MAX_SBEAN_BYTES": "sbean",
    "MAX_SBEAN_CAPSULE_STAGES": "sbean",
    "MAX_SBEAN_DEPTH": "sbean",
    "MAX_SBEAN_LINES": "sbean",
    "PINNED_BEAN_COMMIT": "sbean",
    "PINNED_BEAN_LEAN_TOOLCHAIN": "sbean",
    "PINNED_BEAN_PYPI_VERSION": "sbean",
    "SAMPLE_SBEAN_BEAN": "sbean",
    "SAMPLE_SBEAN_CBEAN": "sbean",
    "SBEAN_VERSION": "sbean",
    "SBeanDocument": "sbean",
    "SBeanError": "sbean",
    "SBeanHeader": "sbean",
    "SBeanValidationResult": "sbean",
    "analyze_sbean_resources": "sbean",
    "canonical_sbean_sha256": "sbean",
    "get_training_races_requiring_bwd": "sbean",
    "parse_sbean": "sbean",
    "validate_sbean": "sbean",
    "verify_sbean_strict": "sbean",
}

__all__ = sorted(_EXPORTS.keys())


def __getattr__(name: str) -> Any:
    submodule = _EXPORTS.get(name)
    if submodule is None:
        raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
    mod = importlib.import_module(f".{submodule}", __name__)
    value = getattr(mod, name)
    globals()[name] = value
    return value
