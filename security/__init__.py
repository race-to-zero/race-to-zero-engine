# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Zero-trust software enforcement controls for Race to Zero.

Modules:
- `instructions`: Signed, capability-bounded agent onboarding manifests
  verified exclusively against an out-of-band local trust keyring.
- `roles`: Independently assigned T0–T5 role capabilities with strict separation
  of duties (points/rank/volume can never grant privileges).
- `fairness`: Per-contributor budgets, canonical deduplication, progressive
  review gating, deficit round-robin queue fairness, and append-only appeals.
- `privacy`: Data minimisation, redaction, and pre-publication leak checks.
"""

from .fairness import (
    AppealRecord,
    ContributionFairnessGate,
    FairnessError,
    FairQueueScheduler,
    SubmissionDecision,
)
from .instructions import (
    DEFAULT_PERMITTED_CAPABILITIES,
    FORBIDDEN_INLINE_KEY_FIELDS,
    FORBIDDEN_WEB_CAPABILITIES,
    INSTRUCTION_MANIFEST_VERSION,
    InstructionManifestError,
    sign_instruction_manifest,
    verify_instruction_manifest,
)
from .privacy import (
    PrivacyError,
    assert_privacy_clean,
    find_privacy_violations,
    sanitize_for_publication,
)
from .roles import (
    ACTION_REQUIRED_ROLE,
    FORBIDDEN_GRANT_INPUTS,
    ActorIdentity,
    Role,
    RoleError,
    RoleRegistry,
    authorize_action,
    count_distinct_approvers,
)

__all__ = [
    "ACTION_REQUIRED_ROLE",
    "ActorIdentity",
    "AppealRecord",
    "ContributionFairnessGate",
    "DEFAULT_PERMITTED_CAPABILITIES",
    "FORBIDDEN_GRANT_INPUTS",
    "FORBIDDEN_INLINE_KEY_FIELDS",
    "FORBIDDEN_WEB_CAPABILITIES",
    "FairQueueScheduler",
    "FairnessError",
    "INSTRUCTION_MANIFEST_VERSION",
    "InstructionManifestError",
    "PrivacyError",
    "Role",
    "RoleError",
    "RoleRegistry",
    "SubmissionDecision",
    "assert_privacy_clean",
    "authorize_action",
    "count_distinct_approvers",
    "find_privacy_violations",
    "sanitize_for_publication",
    "sign_instruction_manifest",
    "verify_instruction_manifest",
]
