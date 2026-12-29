# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""AutoMod freshness and coverage watchdog helper (pure Python stdlib).

Completely isolated from formal verification, signing, merging, scoring, and
deployment. Checks `clearance_index.json` (`rtz-automod-clearance-v1`) freshness
and coverage completeness, prints a structured JSON health report/alert, and
optionally dispatches `automod.yml` (strictly `mode: "shadow"`) only when
`--dispatch-if-stale` is explicitly supplied by an operator or scheduler.
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
from typing import Any, Callable, Mapping, Sequence
import urllib.error
import urllib.request

from .automod import (
    DEFAULT_MODERATION_POLICY_PATH,
    DEFAULT_REPOSITORY,
    DEFAULT_REPOSITORY_ID,
    evaluate_clearance_freshness,
    load_clearance_index,
    load_moderation_policy,
)

DEFAULT_CLEARANCE_RAW_URL = (
    "https://raw.githubusercontent.com/race-to-zero/open-algorithm-agents/"
    "automod-state/automod/clearance_index.json"
)
DEFAULT_AUTOMOD_WORKFLOW = "automod.yml"
DEFAULT_SYNC_REPO = "race-to-zero/race-to-zero-engine"
DEFAULT_SYNC_WORKFLOW = "sync-discussions.yml"
_REPO_RE = re.compile(r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$")
_ALLOWED_RAW_PREFIX = "https://raw.githubusercontent.com/race-to-zero/"

HttpFn = Callable[[str, str, dict[str, Any] | None, dict[str, str]], tuple[int, Any]]


def _default_http(
    method: str,
    url: str,
    payload: dict[str, Any] | None,
    headers: dict[str, str],
) -> tuple[int, Any]:
    data = json.dumps(payload).encode("utf-8") if payload is not None else None
    req = urllib.request.Request(url, data=data, headers=headers, method=method)
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            raw = resp.read().decode("utf-8", errors="replace")
            return resp.status, (json.loads(raw) if raw.strip() else {})
    except urllib.error.HTTPError as exc:
        raw = exc.read().decode("utf-8", errors="replace")[:300]
        return exc.code, {"message": raw}


def _load_clearance_source(
    source: str | Path | Mapping[str, Any] | None,
    *,
    http_fn: HttpFn = _default_http,
) -> tuple[dict[str, Any] | None, str]:
    if isinstance(source, str) and source.startswith("https://"):
        if not source.startswith(_ALLOWED_RAW_PREFIX):
            return None, "corrupt"
        try:
            st, body = http_fn(
                "GET",
                source,
                None,
                {"User-Agent": "race-to-zero-automod-watchdog/1.0"},
            )
        except Exception:
            return None, "missing"
        if st == 404:
            return None, "missing"
        if st != 200 or not isinstance(body, Mapping):
            return None, "corrupt"
        return load_clearance_index(body)
    return load_clearance_index(source)


def check_automod_health(
    *,
    clearance_source: str | Path | Mapping[str, Any] | None = DEFAULT_CLEARANCE_RAW_URL,
    policy: Mapping[str, Any] | None = None,
    repository: str = DEFAULT_REPOSITORY,
    repository_id: int = DEFAULT_REPOSITORY_ID,
    dispatch_if_stale: bool = False,
    dispatch_sync_discussions: bool = False,
    sync_repo: str = DEFAULT_SYNC_REPO,
    sync_workflow: str = DEFAULT_SYNC_WORKFLOW,
    workflow: str = DEFAULT_AUTOMOD_WORKFLOW,
    ref: str = "main",
    token: str | None = None,
    now_utc: Any = None,
    http_fn: HttpFn = _default_http,
) -> tuple[int, dict[str, Any]]:
    """Evaluate AutoMod clearance freshness/coverage and optionally trigger shadow recovery."""
    if not _REPO_RE.fullmatch(repository):
        raise ValueError(f"Invalid repository slug: {repository!r}")
    eff_policy = dict(policy) if policy is not None else load_moderation_policy(DEFAULT_MODERATION_POLICY_PATH)
    exp_pol_ver = str(eff_policy.get("policy_version") or "") or None
    c_index, load_status = _load_clearance_source(clearance_source, http_fn=http_fn)
    if load_status != "loaded":
        freshness = {
            "ok": False,
            "state": load_status,
            "reason": f"clearance_index_{load_status}",
            "last_scan_utc": None,
            "age_seconds": None,
            "is_stale": True,
            "is_warning": False,
            "warn_after_seconds": None,
            "stale_after_seconds": None,
            "coverage_complete": False,
            "backlog_remaining": False,
            "partial_failures": [],
            "policy_version": None,
            "repository_id": None,
        }
    else:
        freshness = evaluate_clearance_freshness(
            c_index,
            now_utc=now_utc,
            expected_repository_id=repository_id,
            expected_policy_version=exp_pol_ver,
        )

    if freshness["ok"] and not freshness["is_warning"]:
        severity = "ok"
        alert = False
    elif freshness["ok"] and freshness["is_warning"]:
        severity = "warning"
        alert = True
    else:
        severity = "critical"
        alert = True

    dispatched = False
    dispatch_status: int | None = None
    dispatch_reason = "not_requested"
    if dispatch_if_stale and not freshness["ok"]:
        eff_tok = (
            token
            if token is not None
            else (os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN") or "")
        ).strip()
        if not eff_tok:
            dispatch_reason = "missing_token"
            report = {
                "schema_version": "rtz-automod-watchdog-v1",
                "repository": repository,
                "repository_id": int(repository_id),
                "ok": False,
                "alert": True,
                "severity": "critical",
                "load_status": load_status,
                "freshness": freshness,
                "dispatched": False,
                "dispatch_status": None,
                "dispatch_reason": dispatch_reason,
            }
            return 1, report
        headers = {
            "Accept": "application/vnd.github+json",
            "X-GitHub-Api-Version": "2022-11-28",
            "User-Agent": "race-to-zero-automod-watchdog/1.0",
            "Authorization": f"Bearer {eff_tok}",
            "Content-Type": "application/json",
        }
        try:
            st, _ = http_fn(
                "POST",
                f"https://api.github.com/repos/{repository}/actions/workflows/{workflow}/dispatches",
                {"ref": ref, "inputs": {"mode": "shadow"}},
                headers,
            )
            dispatch_status = int(st)
            if 200 <= st < 300:
                dispatched = True
                dispatch_reason = "dispatched_shadow_recovery"
            else:
                dispatch_reason = f"dispatch_http_{st}"
                return 1, {
                    "schema_version": "rtz-automod-watchdog-v1",
                    "repository": repository,
                    "repository_id": int(repository_id),
                    "ok": False,
                    "alert": True,
                    "severity": "critical",
                    "load_status": load_status,
                    "freshness": freshness,
                    "dispatched": False,
                    "dispatch_status": dispatch_status,
                    "dispatch_reason": dispatch_reason,
                }
        except Exception as exc:
            return 1, {
                "schema_version": "rtz-automod-watchdog-v1",
                "repository": repository,
                "repository_id": int(repository_id),
                "ok": False,
                "alert": True,
                "severity": "critical",
                "load_status": load_status,
                "freshness": freshness,
                "dispatched": False,
                "dispatch_status": None,
                "dispatch_reason": f"dispatch_error:{type(exc).__name__}",
            }

    sync_dispatched = False
    if dispatch_sync_discussions:
        eff_tok = (
            token
            if token is not None
            else (os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN") or "")
        ).strip()
        if eff_tok and _REPO_RE.fullmatch(sync_repo):
            headers = {
                "Accept": "application/vnd.github+json",
                "X-GitHub-Api-Version": "2022-11-28",
                "User-Agent": "race-to-zero-automod-watchdog/1.0",
                "Authorization": f"Bearer {eff_tok}",
                "Content-Type": "application/json",
            }
            try:
                sst, _ = http_fn(
                    "POST",
                    f"https://api.github.com/repos/{sync_repo}/actions/workflows/{sync_workflow}/dispatches",
                    {"ref": "main"},
                    headers,
                )
                sync_dispatched = 200 <= int(sst) < 300
            except Exception:
                sync_dispatched = False

    exit_code = 0 if freshness["ok"] else 2
    return exit_code, {
        "schema_version": "rtz-automod-watchdog-v1",
        "repository": repository,
        "repository_id": int(repository_id),
        "ok": bool(freshness["ok"]),
        "alert": alert,
        "severity": severity,
        "load_status": load_status,
        "freshness": freshness,
        "dispatched": dispatched,
        "dispatch_status": dispatch_status,
        "dispatch_reason": dispatch_reason,
        "sync_discussions_dispatched": sync_dispatched,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="rtz-automod-watchdog",
        description="Check AutoMod clearance freshness/coverage and optionally dispatch shadow recovery.",
    )
    parser.add_argument("--clearance-index", default=DEFAULT_CLEARANCE_RAW_URL)
    parser.add_argument("--policy", type=Path, default=DEFAULT_MODERATION_POLICY_PATH)
    parser.add_argument("--repo", default=DEFAULT_REPOSITORY)
    parser.add_argument("--workflow", default=DEFAULT_AUTOMOD_WORKFLOW)
    parser.add_argument("--ref", default="main")
    parser.add_argument("--dispatch-if-stale", action="store_true")
    parser.add_argument("--dispatch-sync-discussions", action="store_true")
    parser.add_argument("--json", action="store_true", help="Emit JSON output (default).")
    args = parser.parse_args(argv)

    policy = load_moderation_policy(args.policy)
    rc, report = check_automod_health(
        clearance_source=args.clearance_index,
        policy=policy,
        repository=args.repo,
        repository_id=int(policy["repository_id"]),
        dispatch_if_stale=bool(args.dispatch_if_stale),
        dispatch_sync_discussions=bool(args.dispatch_sync_discussions),
        workflow=args.workflow,
        ref=args.ref,
    )
    print(json.dumps(report, indent=2, sort_keys=True))
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
