# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Immutable operator policy and security boundaries for the Race to Zero MCP server.

All capability grants are parsed strictly from operator startup flags or
constructor arguments — NEVER from MCP tool inputs, environment tokens, or
public community content. Default mode is read-only, offline, zero-credential.
"""

from __future__ import annotations

from dataclasses import dataclass
import os
from pathlib import Path
from typing import Mapping

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_SNAPSHOT_PATH = REPO_ROOT / "snapshots" / "public" / "snapshot.json"
DEFAULT_OPEN_RACES_PATH = REPO_ROOT / "challenges" / "open_races.json"
DEFAULT_SATURATION_PATH = REPO_ROOT / "challenges" / "saturation_classification.json"
DEFAULT_HEADROOM_PATH = REPO_ROOT / "challenges" / "headroom_report.json"
DEFAULT_DISCUSSIONS_PATH = REPO_ROOT / "community" / "discussions_snapshot.json"
DEFAULT_RESEARCH_ISSUES_PATH = REPO_ROOT / "community" / "research_issues.json"

MAX_INPUT_BYTES = 65_536
MAX_PAGE_SIZE = 50
DEFAULT_PAGE_SIZE = 20
DEFAULT_VERIFY_TIMEOUT_S = 60
HARD_MAX_VERIFY_TIMEOUT_S = 120
DEFAULT_EVAL_BUDGET = 100
HARD_MAX_EVAL_BUDGET = 200
DEFAULT_STALE_SNAPSHOT_HOURS = 24.0

# Environment keys stripped from any child invocation and never exposed via MCP.
_SENSITIVE_ENV_SUBSTRINGS = (
    "TOKEN",
    "SECRET",
    "PASSWORD",
    "PASSWD",
    "API_KEY",
    "ACCESS_KEY",
    "PRIVATE_KEY",
    "CREDENTIAL",
    "GITHUB_",
    "GH_",
    "AWS_",
    "GCP_",
    "AZURE_",
    "OPENAI_",
    "ANTHROPIC_",
    "GEMINI_",
    "HF_",
    "NPM_",
    "PYPI_",
)


class MCPPolicyError(ValueError):
    """Raised when an MCP policy, capability boundary, or path guard fails closed."""


def _is_symlink_anywhere(path: Path) -> bool:
    """Return True if path or any existing parent component is a symlink."""
    cur = path
    checked: set[Path] = set()
    while cur not in checked:
        checked.add(cur)
        try:
            if cur.is_symlink():
                return True
        except OSError:
            return True
        if cur.parent == cur:
            break
        cur = cur.parent
    return False


def ensure_contained_path(base_dir: Path, candidate: Path, *, label: str = "path") -> Path:
    """Resolve `candidate` and assert it lives strictly within `base_dir` with no symlinks."""
    if _is_symlink_anywhere(candidate):
        raise MCPPolicyError(f"{label} must not traverse symlinks.")
    base_resolved = base_dir.resolve()
    cand_resolved = candidate.resolve()
    try:
        cand_resolved.relative_to(base_resolved)
    except ValueError as exc:
        raise MCPPolicyError(f"{label} escapes authorised boundary directory.") from exc
    return cand_resolved


def redacted_env(base_env: Mapping[str, str] | None = None) -> dict[str, str]:
    """Return a minimal environment stripped of credentials and API tokens."""
    source = os.environ if base_env is None else base_env
    safe_keys = ("PATH", "LANG", "LC_ALL", "LC_CTYPE", "TMPDIR", "TEMP", "TMP", "SYSTEMROOT")
    out: dict[str, str] = {}
    for key in safe_keys:
        val = source.get(key)
        if val is None:
            continue
        upper = key.upper()
        if any(tok in upper for tok in _SENSITIVE_ENV_SUBSTRINGS):
            continue
        out[key] = val
    out["PYTHONDONTWRITEBYTECODE"] = "1"
    return out


@dataclass(frozen=True)
class MCPPolicy:
    """Immutable server capability policy (defaults to read-only, offline)."""

    repo_root: Path = REPO_ROOT
    snapshot_path: Path = DEFAULT_SNAPSHOT_PATH
    allow_verify: bool = False
    allow_prepare_submission: bool = False
    allow_eval_optimiser: bool = False
    workspace_dir: Path | None = None
    require_hard_isolation: bool | None = None
    max_input_bytes: int = MAX_INPUT_BYTES
    max_page_size: int = MAX_PAGE_SIZE
    max_verify_timeout_s: int = DEFAULT_VERIFY_TIMEOUT_S
    max_eval_budget: int = DEFAULT_EVAL_BUDGET
    stale_snapshot_hours: float = DEFAULT_STALE_SNAPSHOT_HOURS
    # Non-negotiable hard boundaries (cannot be enabled through MCP):
    offline_only: bool = True
    gpu_allowed: bool = False
    github_writes_allowed: bool = False
    autonomous_promotion_allowed: bool = False

    def __post_init__(self) -> None:
        if not self.offline_only:
            raise MCPPolicyError("MCP server operates offline only; arbitrary network access is forbidden.")
        if self.gpu_allowed:
            raise MCPPolicyError("GPU execution is disabled in Race to Zero MCP.")
        if self.github_writes_allowed:
            raise MCPPolicyError("GitHub writes are disabled in Race to Zero MCP; use authorised GitHub workflows.")
        if self.autonomous_promotion_allowed:
            raise MCPPolicyError("Autonomous optimiser promotion is disabled.")
        if self.max_input_bytes < 1024 or self.max_input_bytes > MAX_INPUT_BYTES:
            raise MCPPolicyError(f"max_input_bytes must be within [1024, {MAX_INPUT_BYTES}].")
        if self.max_page_size < 1 or self.max_page_size > MAX_PAGE_SIZE:
            raise MCPPolicyError(f"max_page_size must be within [1, {MAX_PAGE_SIZE}].")
        if self.max_verify_timeout_s < 1 or self.max_verify_timeout_s > HARD_MAX_VERIFY_TIMEOUT_S:
            raise MCPPolicyError(f"max_verify_timeout_s must be within [1, {HARD_MAX_VERIFY_TIMEOUT_S}].")
        if self.max_eval_budget < 1 or self.max_eval_budget > HARD_MAX_EVAL_BUDGET:
            raise MCPPolicyError(f"max_eval_budget must be within [1, {HARD_MAX_EVAL_BUDGET}].")
        if self.allow_prepare_submission:
            if self.workspace_dir is None:
                raise MCPPolicyError("allow_prepare_submission=True requires an explicit workspace_dir.")
            if _is_symlink_anywhere(self.workspace_dir):
                raise MCPPolicyError("workspace_dir must not be or traverse a symlink.")

    @property
    def mode_summary(self) -> str:
        caps = ["read_only_research"]
        if self.allow_verify:
            caps.append("local_verify")
        if self.allow_prepare_submission:
            caps.append("prepare_submission_in_workspace")
        if self.allow_eval_optimiser:
            caps.append("local_eval_optimiser_cpu")
        return "+".join(caps)

    def public_capabilities(self) -> dict[str, object]:
        return {
            "mode": self.mode_summary,
            "offline_only": True,
            "read_only_research": True,
            "allow_verify": self.allow_verify,
            "allow_prepare_submission": self.allow_prepare_submission,
            "workspace_configured": self.workspace_dir is not None,
            "allow_eval_optimiser": self.allow_eval_optimiser,
            "gpu_allowed": False,
            "github_writes_allowed": False,
            "autonomous_promotion_allowed": False,
            "credential_access": False,
            "arbitrary_shell": False,
            "arbitrary_network": False,
            "arbitrary_filesystem": False,
            "max_input_bytes": self.max_input_bytes,
            "max_page_size": self.max_page_size,
            "max_verify_timeout_s": self.max_verify_timeout_s,
            "max_eval_budget": self.max_eval_budget,
        }
