# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Pull-based, offline-capable, decentralised worker for Race to Zero.

Design invariants:
- Zero central scheduler, zero inbound connections, zero auto-spending.
- Zero silent software updates or auto-submission to GitHub.
- All snapshot prose and task descriptions are treated strictly as untrusted data.
- `max_active_tasks` is enforced locally on the contributor's device only; a
  global cross-device quota cannot be enforced without a central coordinator.
- GPU benchmarking remains fail-closed (`bench.DEFAULT_DISPATCH_ENABLED == False`).
"""

from .policy import (
    DEFAULT_ALLOWED_MODES,
    DEFAULT_MAX_ACTIVE_TASKS,
    HARD_MAX_ACTIVE_TASKS,
    LOCAL_QUOTA_NOTICE,
    UNTRUSTED_PROSE_POLICY_NOTICE,
    VALID_MODES,
    WORKER_POLICY_SCHEMA_VERSION,
    WorkerPolicy,
    WorkerPolicyError,
    assert_paid_backend_allowed,
    assert_policy_allows_mode,
    build_default_policy,
    check_software_pins,
    is_revoked,
    load_worker_policy,
    validate_worker_policy,
)
from .selector import (
    SUPPORTED_SEARCH_ADAPTERS,
    TASK_INDEX_SCHEMA_VERSION,
    build_task_index_from_snapshot,
    canonical_submission_sha256,
    classify_submission_novelty,
    score_task,
    select_tasks,
)
from .session import (
    DEFAULT_STATE_DIR,
    compute_backoff_seconds,
    load_snapshot_with_cache,
    parse_duration,
    read_status,
    request_stop,
    run_benchmark_session,
    run_discover_session,
    run_verify_session,
)

__all__ = [
    "DEFAULT_ALLOWED_MODES",
    "DEFAULT_MAX_ACTIVE_TASKS",
    "DEFAULT_STATE_DIR",
    "HARD_MAX_ACTIVE_TASKS",
    "LOCAL_QUOTA_NOTICE",
    "SUPPORTED_SEARCH_ADAPTERS",
    "TASK_INDEX_SCHEMA_VERSION",
    "UNTRUSTED_PROSE_POLICY_NOTICE",
    "VALID_MODES",
    "WORKER_POLICY_SCHEMA_VERSION",
    "WorkerPolicy",
    "WorkerPolicyError",
    "assert_paid_backend_allowed",
    "assert_policy_allows_mode",
    "build_default_policy",
    "build_task_index_from_snapshot",
    "canonical_submission_sha256",
    "check_software_pins",
    "classify_submission_novelty",
    "compute_backoff_seconds",
    "is_revoked",
    "load_snapshot_with_cache",
    "load_worker_policy",
    "parse_duration",
    "read_status",
    "request_stop",
    "run_benchmark_session",
    "run_discover_session",
    "run_verify_session",
    "score_task",
    "select_tasks",
    "validate_worker_policy",
]
