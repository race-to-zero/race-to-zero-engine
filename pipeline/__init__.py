# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Autonomous data-only discovery pipeline (disabled in production by default).

All production feature flags default to `False`:
- `AUTONOMOUS_PIPELINE_ENABLED = False`
- `AUTONOMOUS_INTAKE_ENABLED = False`
- `AUTONOMOUS_PUBLICATION_ENABLED = False`
- `AUTONOMOUS_GPU_DISPATCH_ENABLED = False`
"""

from .abuse import (
    AbuseController,
    AbuseDecision,
    AbuseError,
    AppealRecord,
)
from .boundaries import (
    ALLOWED_DATA_PUBLICATION_PREFIXES,
    BOT_DATA_PUBLISHER,
    BOT_INTAKE_SCREENER,
    BOT_ROLES,
    BOT_VERIFIER_RUNNER,
    FORBIDDEN_DATA_EXTENSIONS,
    PROTECTED_SOFTWARE_PREFIXES,
    BotRole,
    BoundaryError,
    validate_publication_changeset,
)
from .engine import (
    AutonomousPipeline,
    PipelineDisabledError,
    PipelineJob,
)
from .flags import (
    AUTONOMY_CONFIG_SCHEMA_VERSION,
    AUTONOMOUS_GPU_DISPATCH_ENABLED,
    AUTONOMOUS_INTAKE_ENABLED,
    AUTONOMOUS_PIPELINE_ENABLED,
    AUTONOMOUS_PUBLICATION_ENABLED,
    AutonomyConfig,
    AutonomyFlagError,
    SuspensionController,
    default_production_config,
    load_autonomy_config,
)
from .reconciler import (
    ReconciliationError,
    assert_formal_proof_evidence,
    assert_no_llm_acceptance,
    commit_data_batch_atomically,
    order_events_deterministically,
    rebuild_state_from_events,
    reconcile_records,
)

__all__ = [
    "ALLOWED_DATA_PUBLICATION_PREFIXES",
    "AUTONOMOUS_GPU_DISPATCH_ENABLED",
    "AUTONOMOUS_INTAKE_ENABLED",
    "AUTONOMOUS_PIPELINE_ENABLED",
    "AUTONOMOUS_PUBLICATION_ENABLED",
    "AUTONOMY_CONFIG_SCHEMA_VERSION",
    "AbuseController",
    "AbuseDecision",
    "AbuseError",
    "AppealRecord",
    "AutonomousPipeline",
    "AutonomyConfig",
    "AutonomyFlagError",
    "BOT_DATA_PUBLISHER",
    "BOT_INTAKE_SCREENER",
    "BOT_ROLES",
    "BOT_VERIFIER_RUNNER",
    "BotRole",
    "BoundaryError",
    "FORBIDDEN_DATA_EXTENSIONS",
    "PROTECTED_SOFTWARE_PREFIXES",
    "PipelineDisabledError",
    "PipelineJob",
    "ReconciliationError",
    "SuspensionController",
    "assert_formal_proof_evidence",
    "assert_no_llm_acceptance",
    "commit_data_batch_atomically",
    "default_production_config",
    "load_autonomy_config",
    "order_events_deterministically",
    "rebuild_state_from_events",
    "reconcile_records",
    "validate_publication_changeset",
]
