# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Pull-based offline-capable worker sessions, caching, checkpoints, and stop control.

Guarantees:
- Zero central scheduler, zero inbound connections, zero auto-submission.
- Zero auto-spending or silent software updates.
- Graceful offline degradation to cached snapshots/task indexes with ETag /
  conditional-request metadata and exponential backoff tracking.
- Real CPU search only (M03 exact integer add/sub DAG CSE emitting validated
  `.sbean` v1 files; N03 local search reusing `search.engines`). Unimplemented
  draft families report `"unsupported_search_adapter"` honestly.
- GPU benchmarking is strictly fail-closed (`status="gpu_dispatch_disabled"`,
  honoring `bench.DEFAULT_DISPATCH_ENABLED == False`).
"""

from __future__ import annotations

from collections import Counter
from contextlib import contextmanager
from dataclasses import dataclass
from datetime import datetime, timedelta, timezone
import hashlib
import json
import os
from pathlib import Path
import random
import re
import tempfile
import time
from typing import Any, Callable, Iterator, Mapping, Sequence

try:
    import fcntl as _fcntl
except ImportError:  # pragma: no cover - non-POSIX fallback
    _fcntl = None  # type: ignore[assignment]

import bench
from checkers import pipeline as sbean_pipeline
from checkers.bean import sbean
from search import engines as search_engines
from transparency.cas import CASError, parse_strict_json_bytes, sha256_bytes

from .policy import (
    LOCAL_QUOTA_NOTICE,
    UNTRUSTED_PROSE_POLICY_NOTICE,
    WorkerPolicy,
    WorkerPolicyError,
    assert_paid_backend_allowed,
    assert_policy_allows_mode,
    build_default_policy,
    check_software_pins,
    is_revoked,
)
from .selector import (
    build_task_index_from_snapshot,
    canonical_submission_sha256,
    classify_submission_novelty,
    empty_queue_response,
    select_tasks,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_SNAPSHOT_PATH = REPO_ROOT / "snapshots" / "public" / "snapshot.json"
DEFAULT_REGISTRY_PATH = REPO_ROOT / "challenges" / "registry" / "problems.json"
DEFAULT_STATE_DIR = Path.home() / ".rtz" / "worker"

_DURATION_PART_RE = re.compile(r"([0-9]+)([hms])")
_DURATION_INT_RE = re.compile(r"^[0-9]+$")


def _utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _atomic_write_bytes(path: Path, data: bytes) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(dir=str(path.parent), prefix=f".{path.name}.", suffix=".tmp")
    try:
        with os.fdopen(fd, "wb") as fh:
            fh.write(data)
            fh.flush()
            os.fsync(fh.fileno())
        os.replace(tmp_name, path)
    except Exception:
        try:
            os.unlink(tmp_name)
        except OSError:
            pass
        raise


def _atomic_write_json(path: Path, obj: Mapping[str, Any]) -> None:
    raw = (json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode("utf-8")
    _atomic_write_bytes(path, raw)


def parse_duration(spec: str | int) -> int:
    """Parse duration strings like `'30m'`, `'90s'`, `'2h'`, `'1h30m'` into seconds."""
    if isinstance(spec, bool):
        raise ValueError("Duration cannot be a boolean.")
    if isinstance(spec, int):
        if spec < 1 or spec > 86_400:
            raise ValueError(f"Duration seconds={spec} out of bounds [1, 86400].")
        return spec
    if not isinstance(spec, str):
        raise ValueError(f"Unsupported duration type: {type(spec).__name__}.")
    text = spec.strip().lower()
    if not text:
        raise ValueError("Duration string must not be empty.")
    if _DURATION_INT_RE.match(text):
        seconds = int(text)
    else:
        pos = 0
        seconds = 0
        for m in _DURATION_PART_RE.finditer(text):
            if m.start() != pos:
                raise ValueError(f"Invalid duration specification: {spec!r}.")
            val = int(m.group(1))
            unit = m.group(2)
            if unit == "h":
                seconds += val * 3600
            elif unit == "m":
                seconds += val * 60
            else:
                seconds += val
            pos = m.end()
        if pos != len(text):
            raise ValueError(f"Invalid duration specification: {spec!r}.")
    if seconds < 1 or seconds > 86_400:
        raise ValueError(f"Duration {spec!r} ({seconds}s) out of bounds [1, 86400].")
    return seconds


def compute_backoff_seconds(attempt: int, *, base_seconds: int = 30, cap_seconds: int = 3600) -> int:
    """Compute bounded exponential backoff delay for retry/rate-limit handling."""
    exp = max(0, min(attempt, 16))
    return min(cap_seconds, base_seconds * (2 ** exp))


def _resolve_stop_file(policy: WorkerPolicy | None, state_dir: Path) -> Path:
    if policy is not None and policy.stop_file is not None:
        return policy.stop_file
    return state_dir / "STOP"


def _is_stop_requested(policy: WorkerPolicy | None, state_dir: Path) -> tuple[bool, str | None]:
    candidates = [_resolve_stop_file(policy, state_dir)]
    local_stop = state_dir / "STOP"
    if local_stop not in candidates:
        candidates.append(local_stop)
    for stop_path in candidates:
        if stop_path.is_file():
            return True, str(stop_path)
    return False, None


def request_stop(state_dir: str | Path, *, reason: str = "operator_stop_requested") -> dict[str, Any]:
    """Write an emergency/graceful STOP file and update session status."""
    sdir = Path(state_dir)
    sdir.mkdir(parents=True, exist_ok=True)
    stop_path = sdir / "STOP"
    payload = {
        "requested_at": _utc_now(),
        "reason": str(reason)[:256],
        "stop_file": str(stop_path),
    }
    _atomic_write_json(stop_path, payload)

    status_path = sdir / "status.json"
    existing: dict[str, Any] = {}
    if status_path.is_file():
        try:
            existing = json.loads(status_path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            existing = {}
    existing.update({
        "state": "stop_requested",
        "stop_requested": True,
        "stop_file": str(stop_path),
        "stop_reason": payload["reason"],
        "updated_at": payload["requested_at"],
    })
    _atomic_write_json(status_path, existing)
    return payload


def read_status(state_dir: str | Path) -> dict[str, Any]:
    """Inspect current local worker state, checkpoints, staged items, and STOP flag."""
    sdir = Path(state_dir)
    status_path = sdir / "status.json"
    checkpoint_path = sdir / "checkpoint.jsonl"
    staged_dir = sdir / "staged"
    stop_path = sdir / "STOP"

    status_data: dict[str, Any] = {}
    if status_path.is_file():
        try:
            raw = json.loads(status_path.read_text(encoding="utf-8"))
            if isinstance(raw, dict):
                status_data = raw
        except (OSError, json.JSONDecodeError):
            status_data = {"state": "corrupt_status_file"}

    checkpoint_count = 0
    if checkpoint_path.is_file():
        with checkpoint_path.open("r", encoding="utf-8") as fh:
            for line in fh:
                if line.strip():
                    checkpoint_count += 1

    staged_files: list[str] = []
    if staged_dir.is_dir():
        staged_files = sorted(str(p.name) for p in staged_dir.iterdir() if p.is_file())

    return {
        "state_dir": str(sdir),
        "state": status_data.get("state", "idle"),
        "mode": status_data.get("mode"),
        "stop_requested": stop_path.is_file(),
        "stop_file": str(stop_path) if stop_path.is_file() else None,
        "checkpoint_entries": checkpoint_count,
        "staged_count": len(staged_files),
        "staged_files": staged_files[:50],
        "last_session": status_data.get("last_session"),
        "updated_at": status_data.get("updated_at"),
        "local_quota_notice": LOCAL_QUOTA_NOTICE,
    }


def _update_status(state_dir: Path, payload: Mapping[str, Any]) -> None:
    data = dict(payload)
    data["updated_at"] = _utc_now()
    _atomic_write_json(state_dir / "status.json", data)


def load_checkpoint_hashes(state_dir: str | Path) -> set[str]:
    """Load already-evaluated canonical SHA-256 digests from JSONL checkpoint."""
    cp_path = Path(state_dir) / "checkpoint.jsonl"
    seen: set[str] = set()
    if not cp_path.is_file():
        return seen
    with cp_path.open("r", encoding="utf-8") as fh:
        for line in fh:
            line = line.strip()
            if not line:
                continue
            try:
                obj = json.loads(line)
            except json.JSONDecodeError:
                continue
            sha = obj.get("canonical_sha256")
            if isinstance(sha, str) and len(sha) == 64:
                seen.add(sha)
    return seen


def append_checkpoint_event(state_dir: str | Path, event: Mapping[str, Any]) -> None:
    """Append one JSONL checkpoint event durably (fsynced)."""
    sdir = Path(state_dir)
    sdir.mkdir(parents=True, exist_ok=True)
    cp_path = sdir / "checkpoint.jsonl"
    record = dict(event)
    record.setdefault("recorded_at", _utc_now())
    line = json.dumps(record, sort_keys=True, separators=(",", ":"), ensure_ascii=False) + "\n"
    with cp_path.open("a", encoding="utf-8") as fh:
        fh.write(line)
        fh.flush()
        os.fsync(fh.fileno())


def load_snapshot_with_cache(
    snapshot_path: str | Path | None = None,
    *,
    state_dir: str | Path = DEFAULT_STATE_DIR,
    offline: bool = True,
) -> tuple[dict[str, Any], dict[str, Any], dict[str, Any]]:
    """Load snapshot + compact `rtz-task-index-v1` with local ETag cache & offline fallback.

    Never performs unapproved network polling or silent remote updates.
    """
    sdir = Path(state_dir)
    cache_dir = sdir / "cache"
    cached_snap_path = cache_dir / "snapshot.json"
    cached_idx_path = cache_dir / "task_index.json"
    meta_path = cache_dir / "cache_meta.json"

    prev_meta: dict[str, Any] = {}
    if meta_path.is_file():
        try:
            loaded_meta = json.loads(meta_path.read_text(encoding="utf-8"))
            if isinstance(loaded_meta, dict):
                prev_meta = loaded_meta
        except (OSError, json.JSONDecodeError):
            prev_meta = {}

    candidate_path = Path(snapshot_path) if snapshot_path is not None else DEFAULT_SNAPSHOT_PATH
    offline_degraded = False
    warnings: list[str] = []

    if candidate_path.is_file():
        raw_bytes = candidate_path.read_bytes()
        try:
            snap = parse_strict_json_bytes(raw_bytes)
        except CASError as exc:
            raise WorkerPolicyError(f"Snapshot at {candidate_path} failed strict JSON parse: {exc}") from exc
        if not isinstance(snap, dict):
            raise WorkerPolicyError(f"Snapshot root must be an object: {candidate_path}")
        snap_sha = sha256_bytes(raw_bytes)
        etag = f'"{snap_sha}"'
        not_modified = prev_meta.get("etag") == etag and cached_idx_path.is_file()
        if not_modified:
            try:
                task_index = parse_strict_json_bytes(cached_idx_path.read_bytes())
            except CASError:
                task_index = build_task_index_from_snapshot(snap, snapshot_sha256=snap_sha)
                _atomic_write_json(cached_idx_path, task_index)
        else:
            task_index = build_task_index_from_snapshot(snap, snapshot_sha256=snap_sha)
            _atomic_write_bytes(cached_snap_path, raw_bytes)
            _atomic_write_json(cached_idx_path, task_index)
        meta = {
            "source_path": str(candidate_path),
            "etag": etag,
            "conditional_headers": {"If-None-Match": etag},
            "snapshot_sha256": snap_sha,
            "not_modified_cache_hit": not_modified,
            "fetched_at": _utc_now(),
            "consecutive_errors": 0,
            "backoff_seconds": 0,
            "rate_limit_remaining": prev_meta.get("rate_limit_remaining"),
            "rate_limit_reset_utc": prev_meta.get("rate_limit_reset_utc"),
            "offline": offline,
            "offline_degraded": False,
            "warnings": warnings,
        }
        _atomic_write_json(meta_path, meta)
        return snap, task_index, meta

    # Graceful offline degradation to previously cached snapshot/index.
    if cached_snap_path.is_file() and cached_idx_path.is_file():
        offline_degraded = True
        attempts = int(prev_meta.get("consecutive_errors") or 0) + 1
        backoff = compute_backoff_seconds(attempts)
        warnings.append(
            f"Source snapshot unavailable at {candidate_path}; degraded gracefully to local cache."
        )
        snap = parse_strict_json_bytes(cached_snap_path.read_bytes())
        task_index = parse_strict_json_bytes(cached_idx_path.read_bytes())
        meta = {
            "source_path": str(cached_snap_path),
            "etag": prev_meta.get("etag"),
            "conditional_headers": (
                {"If-None-Match": prev_meta["etag"]} if prev_meta.get("etag") else {}
            ),
            "snapshot_sha256": prev_meta.get("snapshot_sha256"),
            "not_modified_cache_hit": True,
            "fetched_at": prev_meta.get("fetched_at"),
            "consecutive_errors": attempts,
            "backoff_seconds": backoff,
            "rate_limit_remaining": prev_meta.get("rate_limit_remaining"),
            "rate_limit_reset_utc": prev_meta.get("rate_limit_reset_utc"),
            "offline": offline,
            "offline_degraded": offline_degraded,
            "warnings": warnings,
        }
        _atomic_write_json(meta_path, meta)
        return snap, task_index, meta

    raise FileNotFoundError(
        f"Snapshot not found at {candidate_path} and no cached snapshot exists under {cache_dir}."
    )


# ---------------------------------------------------------------------------
# Real local CPU search engines (M03 `.sbean` CSE & N03 permutation search)
# ---------------------------------------------------------------------------

def _load_m03_tutorial(registry_path: Path = DEFAULT_REGISTRY_PATH) -> dict[str, Any]:
    data = json.loads(registry_path.read_text(encoding="utf-8"))
    for tut in data.get("tutorials", []):
        if isinstance(tut, dict) and tut.get("id") == "demo-ternary":
            return tut
    raise ValueError("demo-ternary (M03) tutorial not found in registry.")


def _compute_m03_coeffs(
    ops: Sequence[Sequence[Any]],
    out: Sequence[int],
    num_inputs: int = 32,
) -> list[list[int]]:
    regs: list[list[int]] = [
        [1 if i == j else 0 for j in range(num_inputs)]
        for i in range(num_inputs)
    ]
    for idx, step in enumerate(ops):
        op, lhs, rhs = step[0], int(step[1]), int(step[2])
        if lhs < 0 or rhs < 0 or lhs >= len(regs) or rhs >= len(regs):
            raise ValueError(f"M03 op[{idx}] references invalid register ({lhs}, {rhs}).")
        a = regs[lhs]
        b = regs[rhs]
        if op == "add":
            regs.append([a[j] + b[j] for j in range(num_inputs)])
        elif op == "sub":
            regs.append([a[j] - b[j] for j in range(num_inputs)])
        else:
            raise ValueError(f"Unsupported M03 op: {op!r}.")
    return [regs[int(r)] for r in out]


def _render_m03_sbean(
    name: str,
    ops: Sequence[tuple[str, int, int]],
    out: Sequence[int],
    *,
    parent: str | None = None,
    spec_version: int = 1,
    num_inputs: int = 32,
    num_outputs: int = 16,
) -> str:
    safe_name = re.sub(r"[^a-zA-Z0-9_]", "_", name)
    parent_hdr = parent if parent else "none"
    lines = [
        "#@sbean version=1",
        "#@kind bean",
        "#@race M03",
        f"#@spec_version {spec_version}",
        f"#@parent {parent_hdr}",
        f"bean {safe_name}(x: i32[B, {num_inputs}]) -> (y: i32[B, {num_outputs}]) {{",
        "  par p in 0..B {",
    ]
    for i in range(num_inputs):
        lines.append(f"    let r{i} = x[p, {i}]")
    for idx, (op, lhs, rhs) in enumerate(ops):
        sym = "+" if op == "add" else "-"
        lines.append(f"    let r{num_inputs + idx} = r{lhs} {sym} r{rhs}")
    for out_idx, reg_idx in enumerate(out):
        lines.append(f"    y[p, {out_idx}] := r{reg_idx}")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _build_m03_cse_program(
    W: Sequence[Sequence[int]],
    rng: random.Random,
    *,
    randomized_top_k: int = 3,
    min_pair_freq: int = 2,
) -> tuple[list[tuple[str, int, int]], list[int]]:
    """Construct a valid exact binary add/sub DAG for `y = W x` via real CSE."""
    num_inputs = len(W[0])
    rows: list[dict[int, int]] = []
    for row in W:
        rows.append({col: int(val) for col, val in enumerate(row) if int(val) != 0})

    ops: list[tuple[str, int, int]] = []
    next_reg = num_inputs

    while len(ops) < 96:
        pair_counts: Counter[tuple[int, int, int]] = Counter()
        for terms in rows:
            items = sorted(terms.items())
            n = len(items)
            for i in range(n):
                r1, s1 = items[i]
                for j in range(i + 1, n):
                    r2, s2 = items[j]
                    # Canonical pair: (r1, r2, +1) represents r1+r2; (r1, r2, -1) represents r1-r2.
                    rel_sign = 1 if s1 == s2 else -1
                    pair_counts[(r1, r2, rel_sign)] += 1

        candidates = [
            (count, pair)
            for pair, count in pair_counts.items()
            if count >= min_pair_freq
        ]
        if not candidates:
            break
        candidates.sort(key=lambda item: (-item[0], item[1]))
        top_slice = candidates[: max(1, min(randomized_top_k, len(candidates)))]
        _, (r1, r2, rel_sign) = rng.choice(top_slice)

        # Ensure every modified row keeps at least one +1 term (no unary negation in M03 .sbean).
        applicable: list[int] = []
        for idx, terms in enumerate(rows):
            if r1 in terms and r2 in terms:
                s1 = terms[r1]
                s2 = terms[r2]
                if (1 if s1 == s2 else -1) == rel_sign:
                    rem_pos = sum(1 for k, v in terms.items() if k not in (r1, r2) and v > 0)
                    new_sign = s1  # r1+r2 gives +1 if s1=+1 else -1; r1-r2 gives +1 if s1=+1 else -1
                    if rem_pos > 0 or new_sign > 0:
                        applicable.append(idx)

        if len(applicable) < min_pair_freq:
            # Skip pair that would require unary negation in too many rows.
            break

        op_name = "add" if rel_sign == 1 else "sub"
        ops.append((op_name, r1, r2))
        reg = next_reg
        next_reg += 1
        for idx in applicable:
            terms = rows[idx]
            s1 = terms.pop(r1)
            terms.pop(r2)
            terms[reg] = s1

    # Fold remaining terms per row strictly using binary add/sub starting from a +1 term.
    out_regs: list[int] = []
    for row_idx, terms in enumerate(rows):
        positives = sorted(k for k, v in terms.items() if v == 1)
        negatives = sorted(k for k, v in terms.items() if v == -1)
        if not positives:
            raise ValueError(f"M03 row {row_idx} has no positive term left to fold without unary neg.")
        acc = positives[0]
        for reg in positives[1:]:
            ops.append(("add", acc, reg))
            acc = next_reg
            next_reg += 1
        for reg in negatives:
            ops.append(("sub", acc, reg))
            acc = next_reg
            next_reg += 1
        out_regs.append(acc)

    return ops, out_regs


def _search_m03_candidates(
    *,
    budget_iters: int,
    seed: int,
    seen_shas: set[str],
    out_dir: Path,
    state_dir: Path,
    deadline: float,
    stop_check: Callable[[], tuple[bool, str | None]],
) -> dict[str, Any]:
    tut = _load_m03_tutorial()
    W = tut["W"]
    baseline_ops = [(str(o[0]), int(o[1]), int(o[2])) for o in tut["baseline"]["ops"]]
    baseline_out = [int(x) for x in tut["baseline"]["out"]]
    rng = random.Random(seed)

    out_dir.mkdir(parents=True, exist_ok=True)
    accepted: list[dict[str, Any]] = []
    skipped_duplicates = 0
    invalid_rejected = 0
    halted_reason: str | None = None
    iterations_run = 0
    best_cost: int | None = None

    def _stage_candidate(label: str, ops: list[tuple[str, int, int]], out: list[int], iter_idx: int) -> None:
        nonlocal skipped_duplicates, invalid_rejected, best_cost
        # 1. Exact integer matrix verification against W.
        computed = _compute_m03_coeffs(ops, out, num_inputs=len(W[0]))
        if computed != W:
            invalid_rejected += 1
            return
        # 2. Render & validate .sbean v1 strictly.
        sbean_text = _render_m03_sbean(label, ops, out)
        sbean_bytes = sbean_text.encode("utf-8")
        v_res = sbean.validate_sbean(sbean_bytes)
        if not v_res.valid:
            invalid_rejected += 1
            return
        # 3. Canonical deduplication by exact DAG + header content hash (independent of name).
        canon_dag_sha = canonical_submission_sha256({"race": "M03", "ops": ops, "out": out})
        novelty = classify_submission_novelty(canon_dag_sha, seen_shas, race_id="M03")
        if not novelty["is_novel"]:
            skipped_duplicates += 1
            return
        seen_shas.add(canon_dag_sha)
        file_path = out_dir / f"m03_{len(ops)}ops_{canon_dag_sha[:12]}.sbean"
        _atomic_write_bytes(file_path, sbean_bytes)
        cost = len(ops)
        if best_cost is None or cost < best_cost:
            best_cost = cost
        entry = {
            "mode": "discover",
            "race_id": "M03",
            "spec_version": 1,
            "iteration": iter_idx,
            "cost": cost,
            "baseline_cost": len(baseline_ops),
            "canonical_sha256": canon_dag_sha,
            "sbean_sha256": v_res.sha256,
            "sbean_valid": True,
            "bean_lang_checked": v_res.bean_lang_checked,
            "novelty": novelty["classification"],
            "staged_path": str(file_path),
            "auto_submitted": False,
        }
        append_checkpoint_event(state_dir, entry)
        accepted.append(entry)

    for iter_idx in range(max(1, budget_iters)):
        stopped, stop_path = stop_check()
        if stopped:
            halted_reason = f"stop_file_detected:{stop_path}"
            break
        if time.monotonic() >= deadline:
            halted_reason = "time_budget_exhausted"
            break
        iterations_run += 1
        if iter_idx == 0:
            _stage_candidate(f"m03_baseline_{len(baseline_ops)}ops", baseline_ops, baseline_out, iter_idx)
            continue
        top_k = 1 if iter_idx == 1 else rng.choice([2, 3, 4, 6])
        try:
            ops, out = _build_m03_cse_program(W, rng, randomized_top_k=top_k, min_pair_freq=2)
        except ValueError:
            invalid_rejected += 1
            continue
        if len(ops) > 96:
            invalid_rejected += 1
            continue
        _stage_candidate(f"m03_cse_{seed}_{iter_idx}_{len(ops)}ops", ops, out, iter_idx)

    return {
        "race_id": "M03",
        "adapter": "m03_cse_sbean_v1",
        "status": "halted" if halted_reason else "completed",
        "halted_reason": halted_reason,
        "iterations_run": iterations_run,
        "candidates_staged": len(accepted),
        "skipped_duplicates": skipped_duplicates,
        "invalid_rejected": invalid_rejected,
        "best_cost": best_cost,
        "staged": accepted,
    }


def _search_n03_candidates(
    *,
    budget_iters: int,
    seed: int,
    seen_shas: set[str],
    out_dir: Path,
    state_dir: Path,
    deadline: float,
    stop_check: Callable[[], tuple[bool, str | None]],
) -> dict[str, Any]:
    stopped, stop_path = stop_check()
    if stopped:
        return {
            "race_id": "N03",
            "adapter": "n03_local_search_json",
            "status": "halted",
            "halted_reason": f"stop_file_detected:{stop_path}",
            "iterations_run": 0,
            "candidates_staged": 0,
            "skipped_duplicates": 0,
            "invalid_rejected": 0,
            "best_cost": None,
            "staged": [],
        }

    remaining_s = max(0.05, deadline - time.monotonic())
    task = search_engines.make_n03_task()
    engine = search_engines.LocalSearch()
    result = engine.run(
        task,
        seed=seed,
        max_proposals=max(1, budget_iters),
        max_seconds=remaining_s,
    )
    out_dir.mkdir(parents=True, exist_ok=True)
    accepted: list[dict[str, Any]] = []
    skipped_duplicates = 0
    best_cost: int | None = None

    for cand in result.shortlist:
        stopped, stop_path = stop_check()
        if stopped:
            return {
                "race_id": "N03",
                "adapter": "n03_local_search_json",
                "status": "halted",
                "halted_reason": f"stop_file_detected:{stop_path}",
                "iterations_run": result.proposals_attempted,
                "candidates_staged": len(accepted),
                "skipped_duplicates": skipped_duplicates,
                "invalid_rejected": result.invalid_proposals,
                "best_cost": best_cost,
                "staged": accepted,
            }
        plan_obj = {"race_id": "demo-spmv", "spec_version": 1, "parent_id": None, "plan": {"order": list(cand.plan)}}
        canon_sha = canonical_submission_sha256(plan_obj)
        novelty = classify_submission_novelty(canon_sha, seen_shas, race_id="N03")
        if not novelty["is_novel"]:
            skipped_duplicates += 1
            continue
        seen_shas.add(canon_sha)
        out_path = out_dir / f"n03_{cand.cost}reads_{canon_sha[:12]}.json"
        _atomic_write_json(out_path, {
            **plan_obj,
            "cost": cand.cost,
            "scope": "unranked_practice_plan",
            "canonical_sha256": canon_sha,
        })
        if best_cost is None or cand.cost < best_cost:
            best_cost = cand.cost
        entry = {
            "mode": "discover",
            "race_id": "N03",
            "spec_version": 1,
            "cost": cand.cost,
            "canonical_sha256": canon_sha,
            "novelty": novelty["classification"],
            "staged_path": str(out_path),
            "auto_submitted": False,
        }
        append_checkpoint_event(state_dir, entry)
        accepted.append(entry)

    return {
        "race_id": "N03",
        "adapter": "n03_local_search_json",
        "status": "completed",
        "halted_reason": None,
        "iterations_run": result.proposals_attempted,
        "candidates_staged": len(accepted),
        "skipped_duplicates": skipped_duplicates,
        "invalid_rejected": result.invalid_proposals,
        "best_cost": best_cost,
        "staged": accepted,
    }


# ---------------------------------------------------------------------------
# Durable non-exclusive expiring task reservations (zero GitHub Issue spam)
# ---------------------------------------------------------------------------

RESERVATIONS_SCHEMA_VERSION = "rtz-reservations-v1"
RESERVATION_DEFAULT_MAX_PER_AGENT = 1
RESERVATION_HARD_MAX_PER_OWNER = 30
RESERVATION_CHECKIN_INTERVAL_SECONDS = 300   # 5 minutes
RESERVATION_INACTIVITY_EXPIRY_SECONDS = 900  # 15 minutes

_RES_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._:@-]{0,127}$")
_VALID_RELEASE_REASONS: frozenset[str] = frozenset({
    "completed",
    "cancelled",
    "inactivity",
    "stop",
    "manual",
})


class ReservationError(ValueError):
    """Raised on invalid, unauthorized, or quota-exceeding reservation actions."""


def _parse_iso_dt(value: str) -> datetime:
    text = value.strip()
    if text.endswith("Z"):
        text = text[:-1] + "+00:00"
    dt = datetime.fromisoformat(text)
    if dt.tzinfo is None or dt.utcoffset() is None:
        raise ReservationError(f"Timestamp must be timezone-aware UTC: {value!r}.")
    return dt.astimezone(timezone.utc)


def _fmt_iso_dt(dt: datetime) -> str:
    if dt.tzinfo is None or dt.utcoffset() is None:
        raise ReservationError("Timestamp must be timezone-aware UTC.")
    return dt.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


@dataclass(frozen=True)
class ReservationRecord:
    """One durable, non-exclusive, expiring task reservation."""

    reservation_id: str
    task_id: str
    owner_id: str
    agent_id: str
    device_id: str
    idempotency_key: str
    status: str  # "active" | "released" | "expired" | "cancelled"
    release_reason: str | None
    reserved_at: str
    last_checkin_at: str
    checkin_due_at: str
    expires_at: str
    updated_at: str
    non_exclusive: bool = True
    github_issue_opened: bool = False

    def to_dict(self) -> dict[str, Any]:
        return {
            "reservation_id": self.reservation_id,
            "task_id": self.task_id,
            "owner_id": self.owner_id,
            "agent_id": self.agent_id,
            "device_id": self.device_id,
            "idempotency_key": self.idempotency_key,
            "status": self.status,
            "release_reason": self.release_reason,
            "reserved_at": self.reserved_at,
            "last_checkin_at": self.last_checkin_at,
            "checkin_due_at": self.checkin_due_at,
            "expires_at": self.expires_at,
            "updated_at": self.updated_at,
            "non_exclusive": True,
            "github_issue_opened": False,
        }

    @classmethod
    def from_dict(cls, raw: Mapping[str, Any]) -> "ReservationRecord":
        status = str(raw.get("status") or "")
        if status not in ("active", "released", "expired", "cancelled"):
            raise ReservationError(f"Invalid reservation status: {status!r}.")
        return cls(
            reservation_id=str(raw["reservation_id"]),
            task_id=str(raw["task_id"]),
            owner_id=str(raw["owner_id"]),
            agent_id=str(raw["agent_id"]),
            device_id=str(raw["device_id"]),
            idempotency_key=str(raw.get("idempotency_key") or ""),
            status=status,
            release_reason=str(raw["release_reason"]) if raw.get("release_reason") is not None else None,
            reserved_at=str(raw["reserved_at"]),
            last_checkin_at=str(raw["last_checkin_at"]),
            checkin_due_at=str(raw["checkin_due_at"]),
            expires_at=str(raw["expires_at"]),
            updated_at=str(raw["updated_at"]),
            non_exclusive=True,
            github_issue_opened=False,
        )


def _deterministic_res_id(owner_id: str, task_id: str, agent_id: str, idempotency_key: str) -> str:
    seed = f"{owner_id}|{task_id}|{agent_id}|{idempotency_key}".encode("utf-8")
    return f"res-{hashlib.sha256(seed).hexdigest()[:16]}"


def _res_sort_key(rec: ReservationRecord) -> tuple[str, str, str, str]:
    return (rec.reserved_at, rec.owner_id, rec.device_id, rec.reservation_id)


class ReservationManager:
    """Durable, non-exclusive, expiring reservation manager persisted under `state_dir`.

    - Non-exclusive: multiple owners/agents may reserve the same task simultaneously.
    - Default 1 active task per agent; hard ceiling 30 active tasks per numeric
      GitHub owner across all devices (requires explicit `cross_device_opt_in=True`
      to exceed 1).
    - 5-minute check-in cadence; 15-minute inactivity expiry.
    - Idempotent replay on repeated `(owner_id, task_id)` / `idempotency_key`.
    - Deterministic conflict resolution ordered by
      `(reserved_at, owner_id, device_id, reservation_id)`.
    - Zero GitHub Issue spam (`github_issue_opened` is always `False`).
    """

    def __init__(
        self,
        state_dir: str | Path,
        *,
        max_per_agent: int = RESERVATION_DEFAULT_MAX_PER_AGENT,
        max_per_owner: int = RESERVATION_DEFAULT_MAX_PER_AGENT,
        cross_device_opt_in: bool = False,
        checkin_interval_seconds: int = RESERVATION_CHECKIN_INTERVAL_SECONDS,
        inactivity_expiry_seconds: int = RESERVATION_INACTIVITY_EXPIRY_SECONDS,
    ) -> None:
        if isinstance(max_per_agent, bool) or max_per_agent < 1 or max_per_agent > RESERVATION_HARD_MAX_PER_OWNER:
            raise ReservationError(f"max_per_agent must be in [1, {RESERVATION_HARD_MAX_PER_OWNER}].")
        if isinstance(max_per_owner, bool) or max_per_owner < 1 or max_per_owner > RESERVATION_HARD_MAX_PER_OWNER:
            raise ReservationError(f"max_per_owner must be in [1, {RESERVATION_HARD_MAX_PER_OWNER}].")
        if max_per_owner > 1 and not cross_device_opt_in:
            raise ReservationError(
                f"max_per_owner={max_per_owner} > 1 requires explicit cross_device_opt_in=True "
                f"(hard cap {RESERVATION_HARD_MAX_PER_OWNER} per numeric GitHub owner)."
            )
        if checkin_interval_seconds < 1 or inactivity_expiry_seconds < checkin_interval_seconds:
            raise ReservationError("Invalid check-in / inactivity expiry intervals.")

        self.state_dir = Path(state_dir)
        self.state_dir.mkdir(parents=True, exist_ok=True)
        self._store_path = self.state_dir / "reservations.json"
        self._events_path = self.state_dir / "reservations.jsonl"
        self._lock_path = self.state_dir / "reservations.lock"

        self.max_per_agent = int(max_per_agent)
        self.max_per_owner = int(max_per_owner)
        self.cross_device_opt_in = bool(cross_device_opt_in)
        self.checkin_interval_seconds = int(checkin_interval_seconds)
        self.inactivity_expiry_seconds = int(inactivity_expiry_seconds)

    @contextmanager
    def _locked(self) -> Iterator[None]:
        self._lock_path.parent.mkdir(parents=True, exist_ok=True)
        with self._lock_path.open("a+b") as lock_fh:
            if _fcntl is not None:
                _fcntl.flock(lock_fh.fileno(), _fcntl.LOCK_EX)
            try:
                yield
            finally:
                if _fcntl is not None:
                    _fcntl.flock(lock_fh.fileno(), _fcntl.LOCK_UN)

    def _load_locked(self) -> dict[str, ReservationRecord]:
        if not self._store_path.is_file():
            return {}
        try:
            raw = parse_strict_json_bytes(self._store_path.read_bytes())
        except (OSError, CASError) as exc:
            raise ReservationError(f"Corrupt reservation store {self._store_path}: {exc}") from exc
        if not isinstance(raw, Mapping) or raw.get("schema_version") != RESERVATIONS_SCHEMA_VERSION:
            raise ReservationError(f"Invalid reservation store schema in {self._store_path}.")
        items = raw.get("reservations", {})
        if not isinstance(items, Mapping):
            raise ReservationError("reservations field must be an object.")
        return {str(k): ReservationRecord.from_dict(v) for k, v in items.items()}

    def _save_locked(self, records: Mapping[str, ReservationRecord]) -> None:
        payload = {
            "schema_version": RESERVATIONS_SCHEMA_VERSION,
            "non_exclusive": True,
            "github_issue_spam": False,
            "reservations": {k: v.to_dict() for k, v in sorted(records.items())},
        }
        _atomic_write_json(self._store_path, payload)

    def _append_event_locked(self, action: str, rec: ReservationRecord, *, extra: Mapping[str, Any] | None = None) -> None:
        event: dict[str, Any] = {
            "action": action,
            "reservation_id": rec.reservation_id,
            "task_id": rec.task_id,
            "owner_id": rec.owner_id,
            "agent_id": rec.agent_id,
            "device_id": rec.device_id,
            "status": rec.status,
            "release_reason": rec.release_reason,
            "recorded_at": rec.updated_at,
            "non_exclusive": True,
            "github_issue_opened": False,
        }
        if extra:
            event.update(extra)
        line = json.dumps(event, sort_keys=True, separators=(",", ":"), ensure_ascii=False) + "\n"
        with self._events_path.open("a", encoding="utf-8") as fh:
            fh.write(line)
            fh.flush()
            os.fsync(fh.fileno())

    def _validate_owner_id(self, owner_id: int | str) -> str:
        if isinstance(owner_id, bool):
            raise ReservationError("owner_id must be a positive numeric GitHub ID, not bool.")
        if isinstance(owner_id, int):
            if owner_id <= 0:
                raise ReservationError("owner_id must be positive.")
            return str(owner_id)
        if isinstance(owner_id, str) and owner_id.isascii() and owner_id.isdigit() and int(owner_id) > 0:
            return str(int(owner_id))
        raise ReservationError(f"Invalid numeric GitHub owner_id: {owner_id!r}.")

    def _validate_token(self, value: str, name: str) -> str:
        if not isinstance(value, str) or not _RES_ID_RE.fullmatch(value):
            raise ReservationError(f"Invalid {name}: {value!r}.")
        return value

    def _sweep_locked(self, records: dict[str, ReservationRecord], now_utc: datetime) -> list[ReservationRecord]:
        expired: list[ReservationRecord] = []
        now_str = _fmt_iso_dt(now_utc)
        for key, rec in list(records.items()):
            if rec.status != "active":
                continue
            if now_utc >= _parse_iso_dt(rec.expires_at):
                upd = ReservationRecord(
                    **{
                        **rec.to_dict(),
                        "status": "expired",
                        "release_reason": "inactivity",
                        "updated_at": now_str,
                    }
                )
                records[key] = upd
                expired.append(upd)
                self._append_event_locked("expire", upd)
        return expired

    def sweep_expired(self, *, now: datetime | None = None) -> list[ReservationRecord]:
        now_utc = (now or datetime.now(timezone.utc)).astimezone(timezone.utc)
        with self._locked():
            records = self._load_locked()
            expired = self._sweep_locked(records, now_utc)
            if expired:
                self._save_locked(records)
            return sorted(expired, key=_res_sort_key)

    def reserve(
        self,
        *,
        owner_id: int | str,
        task_id: str,
        agent_id: str = "slot-1",
        device_id: str = "local",
        idempotency_key: str | None = None,
        now: datetime | None = None,
    ) -> dict[str, Any]:
        """Acquire a durable, non-exclusive, expiring reservation (idempotent replay)."""
        norm_owner = self._validate_owner_id(owner_id)
        clean_task = self._validate_token(task_id, "task_id")
        clean_agent = self._validate_token(agent_id, "agent_id")
        clean_device = self._validate_token(device_id, "device_id")
        idem = self._validate_token(idempotency_key, "idempotency_key") if idempotency_key else f"{clean_device}:{clean_task}"
        now_utc = (now or datetime.now(timezone.utc)).astimezone(timezone.utc)
        now_str = _fmt_iso_dt(now_utc)

        with self._locked():
            records = self._load_locked()
            self._sweep_locked(records, now_utc)

            # Idempotent replay: exact reservation ID or same active (owner_id, task_id, agent_id).
            res_id = _deterministic_res_id(norm_owner, clean_task, clean_agent, idem)
            existing_exact = records.get(res_id)
            if existing_exact is not None and existing_exact.status == "active":
                return {
                    "created": False,
                    "idempotent_replay": True,
                    "reservation": existing_exact.to_dict(),
                    "github_issue_opened": False,
                }
            for rec in sorted(records.values(), key=_res_sort_key):
                if (
                    rec.status == "active"
                    and rec.owner_id == norm_owner
                    and rec.task_id == clean_task
                    and rec.agent_id == clean_agent
                ):
                    return {
                        "created": False,
                        "idempotent_replay": True,
                        "reservation": rec.to_dict(),
                        "github_issue_opened": False,
                    }

            agent_active = [
                r for r in records.values()
                if r.status == "active" and r.owner_id == norm_owner and r.agent_id == clean_agent
            ]
            if len(agent_active) >= self.max_per_agent:
                raise ReservationError(
                    f"Agent {clean_agent!r} for owner {norm_owner} already has {len(agent_active)} "
                    f"active task(s) (limit {self.max_per_agent})."
                )

            owner_active = [
                r for r in records.values()
                if r.status == "active" and r.owner_id == norm_owner
            ]
            if len(owner_active) >= self.max_per_owner:
                raise ReservationError(
                    f"Owner {norm_owner} already has {len(owner_active)} active task(s) across devices "
                    f"(limit {self.max_per_owner}; hard cap {RESERVATION_HARD_MAX_PER_OWNER})."
                )

            new_rec = ReservationRecord(
                reservation_id=res_id,
                task_id=clean_task,
                owner_id=norm_owner,
                agent_id=clean_agent,
                device_id=clean_device,
                idempotency_key=idem,
                status="active",
                release_reason=None,
                reserved_at=now_str,
                last_checkin_at=now_str,
                checkin_due_at=_fmt_iso_dt(now_utc + timedelta(seconds=self.checkin_interval_seconds)),
                expires_at=_fmt_iso_dt(now_utc + timedelta(seconds=self.inactivity_expiry_seconds)),
                updated_at=now_str,
                non_exclusive=True,
                github_issue_opened=False,
            )
            records[res_id] = new_rec
            self._append_event_locked("reserve", new_rec)
            self._save_locked(records)
            return {
                "created": True,
                "idempotent_replay": False,
                "reservation": new_rec.to_dict(),
                "github_issue_opened": False,
            }

    def checkin(
        self,
        reservation_id: str,
        *,
        owner_id: int | str,
        now: datetime | None = None,
    ) -> ReservationRecord:
        norm_owner = self._validate_owner_id(owner_id)
        now_utc = (now or datetime.now(timezone.utc)).astimezone(timezone.utc)
        now_str = _fmt_iso_dt(now_utc)
        with self._locked():
            records = self._load_locked()
            self._sweep_locked(records, now_utc)
            rec = records.get(reservation_id)
            if rec is None:
                raise ReservationError(f"Reservation not found: {reservation_id!r}.")
            if rec.owner_id != norm_owner:
                raise ReservationError("Owner mismatch on reservation check-in.")
            if rec.status != "active":
                raise ReservationError(
                    f"Cannot check in reservation {reservation_id!r} in status {rec.status!r} "
                    "(expired/released reservations are never silently renewed)."
                )
            upd = ReservationRecord(
                **{
                    **rec.to_dict(),
                    "last_checkin_at": now_str,
                    "checkin_due_at": _fmt_iso_dt(now_utc + timedelta(seconds=self.checkin_interval_seconds)),
                    "expires_at": _fmt_iso_dt(now_utc + timedelta(seconds=self.inactivity_expiry_seconds)),
                    "updated_at": now_str,
                }
            )
            records[reservation_id] = upd
            self._append_event_locked("checkin", upd)
            self._save_locked(records)
            return upd

    def release(
        self,
        reservation_id: str,
        *,
        owner_id: int | str,
        reason: str = "completed",
        now: datetime | None = None,
    ) -> ReservationRecord:
        norm_owner = self._validate_owner_id(owner_id)
        if reason not in _VALID_RELEASE_REASONS:
            raise ReservationError(f"Invalid release reason {reason!r}; allowed: {sorted(_VALID_RELEASE_REASONS)}.")
        now_utc = (now or datetime.now(timezone.utc)).astimezone(timezone.utc)
        now_str = _fmt_iso_dt(now_utc)
        with self._locked():
            records = self._load_locked()
            rec = records.get(reservation_id)
            if rec is None:
                raise ReservationError(f"Reservation not found: {reservation_id!r}.")
            if rec.owner_id != norm_owner:
                raise ReservationError("Owner mismatch on reservation release.")
            if rec.status != "active":
                return rec
            new_status = "cancelled" if reason == "cancelled" else ("expired" if reason == "inactivity" else "released")
            upd = ReservationRecord(
                **{
                    **rec.to_dict(),
                    "status": new_status,
                    "release_reason": reason,
                    "updated_at": now_str,
                }
            )
            records[reservation_id] = upd
            self._append_event_locked("release", upd)
            self._save_locked(records)
            return upd

    def cancel(self, reservation_id: str, *, owner_id: int | str, now: datetime | None = None) -> ReservationRecord:
        return self.release(reservation_id, owner_id=owner_id, reason="cancelled", now=now)

    def release_all_for_agent(
        self,
        *,
        owner_id: int | str,
        agent_id: str | None = None,
        reason: str = "stop",
        now: datetime | None = None,
    ) -> list[ReservationRecord]:
        norm_owner = self._validate_owner_id(owner_id)
        if reason not in _VALID_RELEASE_REASONS:
            raise ReservationError(f"Invalid release reason {reason!r}.")
        now_utc = (now or datetime.now(timezone.utc)).astimezone(timezone.utc)
        now_str = _fmt_iso_dt(now_utc)
        released: list[ReservationRecord] = []
        with self._locked():
            records = self._load_locked()
            for key, rec in list(records.items()):
                if rec.status != "active" or rec.owner_id != norm_owner:
                    continue
                if agent_id is not None and rec.agent_id != agent_id:
                    continue
                upd = ReservationRecord(
                    **{
                        **rec.to_dict(),
                        "status": "cancelled" if reason == "cancelled" else "released",
                        "release_reason": reason,
                        "updated_at": now_str,
                    }
                )
                records[key] = upd
                released.append(upd)
                self._append_event_locked("release", upd)
            if released:
                self._save_locked(records)
        return sorted(released, key=_res_sort_key)

    def active_for_owner(self, owner_id: int | str, *, now: datetime | None = None) -> list[ReservationRecord]:
        norm_owner = self._validate_owner_id(owner_id)
        now_utc = (now or datetime.now(timezone.utc)).astimezone(timezone.utc)
        with self._locked():
            records = self._load_locked()
            expired = self._sweep_locked(records, now_utc)
            if expired:
                self._save_locked(records)
            return sorted(
                (r for r in records.values() if r.status == "active" and r.owner_id == norm_owner),
                key=_res_sort_key,
            )

    def active_for_task(self, task_id: str, *, now: datetime | None = None) -> list[ReservationRecord]:
        clean_task = self._validate_token(task_id, "task_id")
        now_utc = (now or datetime.now(timezone.utc)).astimezone(timezone.utc)
        with self._locked():
            records = self._load_locked()
            expired = self._sweep_locked(records, now_utc)
            if expired:
                self._save_locked(records)
            return sorted(
                (r for r in records.values() if r.status == "active" and r.task_id == clean_task),
                key=_res_sort_key,
            )

    def reconcile_records(
        self,
        incoming: Sequence[Mapping[str, Any]],
        *,
        now: datetime | None = None,
    ) -> dict[str, Any]:
        """Deterministically merge reservation records from multiple devices.

        Conflict rule:
        - Terminal states (`released`, `expired`, `cancelled`) beat stale `active`.
        - For two states of equal rank, newer `updated_at` wins, then deterministic
          tie-break by `(reserved_at, owner_id, device_id, reservation_id)`.
        - Enforces hard cap of `max_per_owner` (<= 30) active tasks per owner
          deterministically: oldest `(reserved_at, owner_id, device_id, reservation_id)`
          records stay active and overflow is cancelled with `release_reason='cancelled'`.
        """
        now_utc = (now or datetime.now(timezone.utc)).astimezone(timezone.utc)
        now_str = _fmt_iso_dt(now_utc)
        terminal_rank = {"active": 0, "released": 1, "expired": 1, "cancelled": 1}

        with self._locked():
            records = self._load_locked()
            for raw in incoming:
                cand = ReservationRecord.from_dict(raw)
                cur = records.get(cand.reservation_id)
                if cur is None:
                    records[cand.reservation_id] = cand
                else:
                    cur_key = (terminal_rank[cur.status], cur.updated_at, _res_sort_key(cur))
                    cand_key = (terminal_rank[cand.status], cand.updated_at, _res_sort_key(cand))
                    if cand_key > cur_key:
                        records[cand.reservation_id] = cand

            self._sweep_locked(records, now_utc)

            # Enforce per-owner cap deterministically across merged device views.
            by_owner: dict[str, list[ReservationRecord]] = {}
            for rec in records.values():
                if rec.status == "active":
                    by_owner.setdefault(rec.owner_id, []).append(rec)

            overflow_cancelled: list[str] = []
            for owner_id, items in sorted(by_owner.items()):
                items.sort(key=_res_sort_key)
                if len(items) > self.max_per_owner:
                    for extra in items[self.max_per_owner:]:
                        upd = ReservationRecord(
                            **{
                                **extra.to_dict(),
                                "status": "cancelled",
                                "release_reason": "cancelled",
                                "updated_at": now_str,
                            }
                        )
                        records[extra.reservation_id] = upd
                        overflow_cancelled.append(extra.reservation_id)
                        self._append_event_locked("reconcile_overflow_cancel", upd)

            self._save_locked(records)
            return {
                "total_records": len(records),
                "active_records": sum(1 for r in records.values() if r.status == "active"),
                "overflow_cancelled": overflow_cancelled,
                "ordered_active_ids": [
                    r.reservation_id
                    for r in sorted((r for r in records.values() if r.status == "active"), key=_res_sort_key)
                ],
            }


def run_discover_session(
    *,
    policy: WorkerPolicy | None = None,
    race_id: str | None = None,
    time_budget_seconds: int | None = None,
    budget_iters: int = 16,
    snapshot_path: str | Path | None = None,
    state_dir: str | Path = DEFAULT_STATE_DIR,
    out_dir: str | Path | None = None,
    offline: bool = True,
    seed: int = 0,
    include_drafts: bool = False,
    reservation_manager: ReservationManager | None = None,
    owner_id: int | str | None = None,
    agent_id: str = "slot-1",
    device_id: str = "local",
) -> dict[str, Any]:
    """Run one bounded, pull-based, offline-capable local discovery session.

    Never auto-submits, opens GitHub Issues, spends money, or touches GPU hardware.
    Defaults to `include_drafts=False` and returns an honest empty-queue payload
    instead of substituting the solved 8-row N03 tutorial.
    """
    eff_policy = policy if policy is not None else build_default_policy()
    assert_policy_allows_mode(eff_policy, "discover")
    assert_paid_backend_allowed(eff_policy, 0.0)
    pin_check = check_software_pins(eff_policy)

    sdir = Path(state_dir)
    sdir.mkdir(parents=True, exist_ok=True)
    staged_dir = Path(out_dir) if out_dir is not None else (sdir / "staged")
    budget_s = eff_policy.time_budget_seconds if time_budget_seconds is None else min(
        parse_duration(time_budget_seconds), eff_policy.time_budget_seconds
    )

    stopped, stop_path = _is_stop_requested(eff_policy, sdir)
    if stopped:
        report = {
            "command": "discover",
            "status": "halted",
            "halted_reason": f"stop_file_detected:{stop_path}",
            "auto_submitted": False,
            "gpu_executed": False,
            "spend_usd": 0.0,
            "software_pins": pin_check,
            "local_quota_notice": LOCAL_QUOTA_NOTICE,
            "untrusted_prose_notice": UNTRUSTED_PROSE_POLICY_NOTICE,
            "results": [],
        }
        _update_status(sdir, {"state": "halted", "mode": "discover", "last_session": report})
        return report

    if race_id is not None:
        revoked, matched = is_revoked(eff_policy, race_id=race_id)
        if revoked:
            report = {
                "command": "discover",
                "status": "revoked",
                "race_id": race_id,
                "revoked_id": matched,
                "auto_submitted": False,
                "gpu_executed": False,
                "spend_usd": 0.0,
                "software_pins": pin_check,
                "results": [],
            }
            _update_status(sdir, {"state": "revoked", "mode": "discover", "last_session": report})
            return report

    _, task_index, cache_meta = load_snapshot_with_cache(
        snapshot_path, state_dir=sdir, offline=offline
    )

    if race_id is not None:
        target_races = [race_id]
        chosen: list[dict[str, Any]] = []
    else:
        chosen = select_tasks(
            task_index,
            eff_policy,
            seed=seed,
            limit=eff_policy.max_active_tasks,
            include_drafts=include_drafts,
        )
        if not chosen:
            empty_info = empty_queue_response(task_index, eff_policy)
            report = {
                "command": "discover",
                "status": "no_eligible_open_tasks",
                "seed": seed,
                "time_budget_seconds": budget_s,
                "selected_races": [],
                "substituted_tutorial": False,
                "empty_queue": empty_info,
                "cache": cache_meta,
                "software_pins": pin_check,
                "auto_submitted": False,
                "gpu_executed": False,
                "spend_usd": 0.0,
                "local_quota_notice": LOCAL_QUOTA_NOTICE,
                "untrusted_prose_notice": UNTRUSTED_PROSE_POLICY_NOTICE,
                "results": [],
            }
            _update_status(sdir, {"state": "no_eligible_open_tasks", "mode": "discover", "last_session": report})
            return report
        target_races = [str(t["race_id"]) for t in chosen]

    active_reservations: list[str] = []
    if reservation_manager is not None and owner_id is not None:
        for rid in target_races:
            res_out = reservation_manager.reserve(
                owner_id=owner_id,
                task_id=f"{rid}-active",
                agent_id=agent_id,
                device_id=device_id,
            )
            active_reservations.append(res_out["reservation"]["reservation_id"])

    deadline = time.monotonic() + budget_s
    seen_shas = load_checkpoint_hashes(sdir)
    results: list[dict[str, Any]] = []
    overall_status = "completed"

    def _stop_check() -> tuple[bool, str | None]:
        return _is_stop_requested(eff_policy, sdir)

    try:
        for rid in target_races:
            revoked, matched = is_revoked(eff_policy, race_id=rid)
            if revoked:
                results.append({"race_id": rid, "status": "revoked", "revoked_id": matched, "staged": []})
                continue
            if rid == "M03":
                res = _search_m03_candidates(
                    budget_iters=budget_iters,
                    seed=seed,
                    seen_shas=seen_shas,
                    out_dir=staged_dir,
                    state_dir=sdir,
                    deadline=deadline,
                    stop_check=_stop_check,
                )
                results.append(res)
                if res["status"] == "halted":
                    overall_status = "halted"
                    break
            elif rid in ("N03", "demo-spmv"):
                res = _search_n03_candidates(
                    budget_iters=budget_iters,
                    seed=seed,
                    seen_shas=seen_shas,
                    out_dir=staged_dir,
                    state_dir=sdir,
                    deadline=deadline,
                    stop_check=_stop_check,
                )
                results.append(res)
                if res["status"] == "halted":
                    overall_status = "halted"
                    break
            else:
                results.append({
                    "race_id": rid,
                    "adapter": None,
                    "status": "unsupported_search_adapter",
                    "reason": (
                        f"No local CPU search adapter is implemented for draft/race {rid!r}. "
                        "Supported local adapters: M03, N03 (demo-spmv)."
                    ),
                    "candidates_staged": 0,
                    "staged": [],
                })
    finally:
        if reservation_manager is not None and owner_id is not None and active_reservations:
            rel_reason = "stop" if overall_status == "halted" else "completed"
            for res_id in active_reservations:
                try:
                    reservation_manager.release(res_id, owner_id=owner_id, reason=rel_reason)
                except ReservationError:
                    pass

    report = {
        "command": "discover",
        "status": overall_status,
        "seed": seed,
        "time_budget_seconds": budget_s,
        "selected_races": target_races,
        "cache": cache_meta,
        "software_pins": pin_check,
        "auto_submitted": False,
        "gpu_executed": False,
        "spend_usd": 0.0,
        "local_quota_notice": LOCAL_QUOTA_NOTICE,
        "untrusted_prose_notice": UNTRUSTED_PROSE_POLICY_NOTICE,
        "results": results,
    }
    _update_status(sdir, {"state": overall_status, "mode": "discover", "last_session": report})
    return report


def run_verify_session(
    *,
    policy: WorkerPolicy | None = None,
    bundle_path: str | Path | None = None,
    targets: Sequence[str | Path] | None = None,
    time_budget_seconds: int | None = None,
    replay_lean: bool = False,
    strict_bean: bool = False,
    keyring_path: str | Path | None = None,
    snapshot_path: str | Path | None = None,
    state_dir: str | Path = DEFAULT_STATE_DIR,
    offline: bool = True,
    production_isolation: bool | None = None,
    isolation_policy: Any | None = None,
) -> dict[str, Any]:
    """Run bounded offline verification on a bundle or `.sbean` targets."""
    from security import sandbox as rtz_sandbox

    eff_policy = policy if policy is not None else build_default_policy()
    assert_policy_allows_mode(eff_policy, "verify")
    assert_paid_backend_allowed(eff_policy, 0.0)
    pin_check = check_software_pins(eff_policy)

    sdir = Path(state_dir)
    sdir.mkdir(parents=True, exist_ok=True)
    if isolation_policy is not None:
        eff_iso_policy: rtz_sandbox.IsolationPolicy | None = isolation_policy
        eff_prod_iso = bool(
            eff_iso_policy.mode == "production"
            or eff_iso_policy.require_hard_isolation
            or eff_iso_policy.require_cgroup_limits
            or eff_iso_policy.require_network_isolation
            or eff_iso_policy.require_fs_isolation
        )
    else:
        eff_prod_iso = (
            rtz_sandbox.is_production_isolation_required()
            if production_isolation is None
            else bool(production_isolation)
        )
        eff_iso_policy = rtz_sandbox.production_isolation_policy() if eff_prod_iso else None

    iso_receipt = rtz_sandbox.evaluate_isolation_policy(eff_iso_policy)
    iso_dict = iso_receipt.to_dict()

    if eff_prod_iso and iso_receipt.sandbox_status == "unavailable":
        caps = iso_receipt.available_isolation
        missing_iso: list[str] = []
        if not caps.get("hard_network_isolation"):
            missing_iso.append("hard_network_isolation")
        if not caps.get("hard_fs_isolation"):
            missing_iso.append("hard_fs_isolation")
        if not caps.get("hard_cgroup_limits"):
            missing_iso.append("hard_cgroup_limits")
        report = {
            "command": "verify",
            "status": "sandbox_unavailable",
            "production_isolation": True,
            "missing_isolation": missing_iso,
            "isolation_receipt": iso_dict,
            "results": [],
            "software_pins": pin_check,
        }
        _update_status(sdir, {"state": "sandbox_unavailable", "mode": "verify", "last_session": report})
        return report

    budget_s = eff_policy.time_budget_seconds if time_budget_seconds is None else min(
        parse_duration(time_budget_seconds), eff_policy.time_budget_seconds
    )

    stopped, stop_path = _is_stop_requested(eff_policy, sdir)
    if stopped:
        report = {
            "command": "verify",
            "status": "halted",
            "halted_reason": f"stop_file_detected:{stop_path}",
            "results": [],
            "software_pins": pin_check,
        }
        _update_status(sdir, {"state": "halted", "mode": "verify", "last_session": report})
        return report

    deadline = time.monotonic() + budget_s
    results: list[dict[str, Any]] = []
    overall_status = "passed"

    if bundle_path is not None:
        bp = Path(bundle_path)
        if not bp.exists():
            report = {
                "command": "verify",
                "status": "error",
                "bundle_path": str(bp),
                "error": f"Bundle path not found: {bp}",
                "results": [],
            }
            _update_status(sdir, {"state": "error", "mode": "verify", "last_session": report})
            return report
        # Lazy import so worker stays decoupled while transparency.bundle lands concurrently.
        try:
            from transparency import bundle as t_bundle  # type: ignore[import-not-found]
        except ImportError:
            report = {
                "command": "verify",
                "status": "bundle_verifier_unavailable",
                "bundle_path": str(bp),
                "error": "transparency.bundle is not installed in this checkout.",
                "results": [],
            }
            _update_status(sdir, {"state": "unavailable", "mode": "verify", "last_session": report})
            return report
        verify_fn = getattr(t_bundle, "verify_bundle_file", None)
        if not callable(verify_fn):
            report = {
                "command": "verify",
                "status": "bundle_verifier_unavailable",
                "bundle_path": str(bp),
                "error": "transparency.bundle exposes no verify_bundle_file function.",
                "results": [],
            }
            _update_status(sdir, {"state": "unavailable", "mode": "verify", "last_session": report})
            return report
        keyring_obj = None
        if keyring_path is not None:
            kp = Path(keyring_path)
            if kp.is_file():
                from transparency.signing import load_keyring

                keyring_obj = load_keyring(kp)
        b_res = verify_fn(
            bp,
            replay_lean=replay_lean,
            strict_bean=strict_bean,
            keyring=keyring_obj,
            isolation_policy=eff_iso_policy,
        )
        ok = isinstance(b_res, Mapping) and b_res.get("status") == "passed"
        overall_status = "passed" if ok else "failed"
        b_dict = dict(b_res) if isinstance(b_res, Mapping) else {"result": b_res}
        if isinstance(b_dict.get("isolation_receipt"), Mapping):
            iso_dict = dict(b_dict["isolation_receipt"])
        append_checkpoint_event(sdir, {
            "mode": "verify",
            "target_kind": "bundle",
            "bundle_path": str(bp),
            "canonical_sha256": (
                b_dict.get("canonical_sbean_sha256")
                or b_dict.get("bundle_sha256")
                or sha256_bytes(bp.read_bytes() if bp.is_file() else str(bp).encode("utf-8"))
            ),
            "status": overall_status,
        })
        results.append({"target": str(bp), "target_kind": "bundle", **b_dict})
    else:
        file_targets: list[Path] = []
        if targets:
            for item in targets:
                p = Path(item)
                if p.is_dir():
                    file_targets.extend(sorted(p.glob("*.sbean")))
                elif p.is_file():
                    file_targets.append(p)
                else:
                    results.append({"target": str(p), "status": "error", "error": f"Path not found: {p}"})
                    overall_status = "failed"
        else:
            staged_dir = sdir / "staged"
            if staged_dir.is_dir():
                file_targets = sorted(staged_dir.glob("*.sbean"))
            if snapshot_path is not None:
                load_snapshot_with_cache(snapshot_path, state_dir=sdir, offline=offline)

        for fp in file_targets:
            stopped, stop_path = _is_stop_requested(eff_policy, sdir)
            if stopped:
                overall_status = "halted"
                results.append({"target": str(fp), "status": "halted", "halted_reason": f"stop_file_detected:{stop_path}"})
                break
            if time.monotonic() >= deadline:
                overall_status = "halted"
                results.append({"target": str(fp), "status": "halted", "halted_reason": "time_budget_exhausted"})
                break
            p_res = sbean_pipeline.run_sbean_pipeline(
                fp,
                replay_lean=replay_lean,
                strict_bean=strict_bean,
                isolation_policy=eff_iso_policy,
            )
            if isinstance(p_res.get("isolation_receipt"), Mapping):
                iso_dict = dict(p_res["isolation_receipt"])
            revoked, matched = is_revoked(eff_policy, race_id=p_res.get("race_id"))
            if revoked:
                overall_status = "revoked"
                entry = {
                    "target": str(fp),
                    "race_id": p_res.get("race_id"),
                    "status": "revoked",
                    "revoked_id": matched,
                    "canonical_sha256": p_res.get("canonical_sbean_sha256"),
                }
            else:
                has_fail = any(
                    dim.get("status") == "failed" for dim in p_res.get("dimensions", {}).values()
                )
                if has_fail:
                    status = "failed"
                    overall_status = "failed"
                elif p_res.get("eligible_for_record"):
                    status = "passed"
                else:
                    status = "checked_pending_proof"
                    if overall_status == "passed":
                        overall_status = "incomplete"
                entry = {
                    "target": str(fp),
                    "race_id": p_res.get("race_id"),
                    "spec_version": p_res.get("spec_version"),
                    "status": status,
                    "pipeline_status": p_res.get("status"),
                    "eligible_for_record": p_res.get("eligible_for_record"),
                    "derived_cost": p_res.get("derived_cost"),
                    "canonical_sha256": p_res.get("canonical_sbean_sha256"),
                    "dimensions": p_res.get("dimensions"),
                }
            append_checkpoint_event(sdir, {
                "mode": "verify",
                "target_kind": "sbean",
                "target": str(fp),
                "race_id": entry.get("race_id"),
                "canonical_sha256": entry.get("canonical_sha256"),
                "status": entry["status"],
            })
            results.append(entry)

    report = {
        "command": "verify",
        "status": overall_status,
        "offline": offline,
        "production_isolation": eff_prod_iso,
        "isolation_receipt": iso_dict,
        "replay_lean": replay_lean,
        "strict_bean": strict_bean,
        "targets_checked": len(results),
        "software_pins": pin_check,
        "results": results,
    }
    _update_status(sdir, {"state": overall_status, "mode": "verify", "last_session": report})
    return report


def run_benchmark_session(
    *,
    policy: WorkerPolicy | None = None,
    race_id: str | None = None,
    time_budget_seconds: int | None = None,
    state_dir: str | Path = DEFAULT_STATE_DIR,
) -> dict[str, Any]:
    """Fail-closed CPU dry-run respecting ``security/capabilities.json`` and ``bench.DEFAULT_DISPATCH_ENABLED``."""
    sdir = Path(state_dir)
    sdir.mkdir(parents=True, exist_ok=True)
    eff_policy = policy if policy is not None else build_default_policy()
    dispatch_enabled = bool(getattr(bench, "DEFAULT_DISPATCH_ENABLED", False))
    try:
        from security.capabilities import get_capability, load_capabilities

        caps_doc = load_capabilities()
        gpu_cap = get_capability("gpu_benchmarking", doc=caps_doc)
        capability_status = str(gpu_cap["status"])
        gpu_notice = str(caps_doc["public_notices"]["gpu_notice"])
    except Exception:
        capability_status = "disabled_by_policy"
        gpu_notice = "GPU benchmarking is planned for a future release."
    report = {
        "command": "benchmark",
        "status": "gpu_dispatch_disabled",
        "capability_status": capability_status,
        "notice": gpu_notice,
        "race_id": race_id,
        "time_budget_seconds": (
            eff_policy.time_budget_seconds
            if time_budget_seconds is None
            else min(parse_duration(time_budget_seconds), eff_policy.time_budget_seconds)
        ),
        "default_dispatch_enabled": dispatch_enabled,
        "gpu_executed": False,
        "cuda_invoked": False,
        "spend_usd": 0.0,
        "reason": (
            f"{gpu_notice} GPU benchmarking is {capability_status} "
            "(bench.DEFAULT_DISPATCH_ENABLED == False). "
            "Zero GPU/CUDA commands were executed."
        ),
        "local_quota_notice": LOCAL_QUOTA_NOTICE,
    }
    _update_status(sdir, {"state": "gpu_dispatch_disabled", "mode": "benchmark", "last_session": report})
    return report
