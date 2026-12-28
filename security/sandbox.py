# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Disposable CPU isolation sandbox using bubblewrap (`bwrap`), cgroups v2 (`systemd-run`), and `rlimit`.

Honest capability detection & fail-closed contract:
- Probes `/usr/bin/bwrap`, `/usr/bin/unshare`, `/usr/bin/systemd-run --user --scope`,
  and `resource` (`RLIMIT_CPU`, `RLIMIT_FSIZE`).
- Mounts NO `/home`, NO `/root`, NO `.git`, NO `.ssh`, NO credentials; clears env
  (`--clearenv`), sets `PATH=/usr/bin:/bin`, and copies only validated relative
  `workdir_files` into a disposable temp dir cleaned up unconditionally in `finally`.
- Uses `RLIMIT_CPU` and `RLIMIT_FSIZE` only (avoids `RLIMIT_AS` / `RLIMIT_DATA`
  for Lean 4 virtual address space compatibility).
- **Fails closed**: when `require_hard_isolation=True` and `bwrap` network/FS
  isolation is unavailable, returns `SandboxResult(status="unavailable", executed=False)`
  and NEVER runs the command unsandboxed!
"""

from __future__ import annotations

from dataclasses import dataclass
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import tempfile
from typing import Any, Mapping, Sequence

_FORBIDDEN_ENV_RE = re.compile(
    r"(?:TOKEN|SECRET|PASSWORD|PRIVATE_KEY|SIGNING_KEY|AWS_|GH_|GITHUB_|SSH_|CREDENTIAL|AUTH)",
    re.IGNORECASE,
)
_FORBIDDEN_BIND_PREFIXES: tuple[str, ...] = (
    "/home",
    "/root",
    "/etc/shadow",
    "/etc/gshadow",
    "/var/run",
    "/run/docker.sock",
)
_FORBIDDEN_BIND_SUBSTRINGS: tuple[str, ...] = (
    "/.git",
    "/.ssh",
    "/.gnupg",
    "/.aws",
    "/.config/gh",
)
_TRUSTED_HOME_TOOLCHAIN_RE = re.compile(
    r"^/home/[^/]+/(?:\.elan/toolchains/[^/]+|\.cache/rtz-bean-lean/[^/]+)(?:/.*)?$"
)


def is_production_isolation_required() -> bool:
    """Return True when `RTZ_PRODUCTION_ISOLATION=1` mandates hard sandbox + cgroups v2."""
    return os.environ.get("RTZ_PRODUCTION_ISOLATION") == "1"


SKIPPED_LIVE_TEST_NOTE = "skipped_live_test_does_not_satisfy_production_readiness"


def _require_strict_bool(value: Any, label: str) -> bool:
    if type(value) is not bool:
        raise ValueError(f"{label} must be a strict bool (got {type(value).__name__}: {value!r}).")
    return value


def _require_strict_int_min(value: Any, lo: int, label: str) -> int:
    if type(value) is not int or value < lo:
        raise ValueError(f"{label} must be an integer >= {lo} (got {type(value).__name__}: {value!r}).")
    return value


@dataclass(frozen=True)
class IsolationPolicy:
    """Explicit isolation policy passed across all verification entry points."""

    mode: str = "production"  # "development" | "production"
    require_hard_isolation: bool = True
    require_cgroup_limits: bool = True
    require_network_isolation: bool = True
    require_fs_isolation: bool = True
    memory_max_mb: int = 2048
    cpu_seconds: int = 60
    pids_max: int = 64
    fsize_mb: int = 64
    wall_timeout_seconds: int = 90

    def __post_init__(self) -> None:
        if type(self.mode) is not str or self.mode not in ("development", "production"):
            raise ValueError(f"IsolationPolicy.mode must be 'development' or 'production', got {self.mode!r}.")
        for field_name in (
            "require_hard_isolation",
            "require_cgroup_limits",
            "require_network_isolation",
            "require_fs_isolation",
        ):
            flag = _require_strict_bool(getattr(self, field_name), f"IsolationPolicy.{field_name}")
            if self.mode == "production" and not flag:
                raise ValueError(
                    f"Production IsolationPolicy forbids disabling {field_name}."
                )
        _require_strict_int_min(self.memory_max_mb, 16, "memory_max_mb")
        _require_strict_int_min(self.cpu_seconds, 1, "cpu_seconds")
        _require_strict_int_min(self.pids_max, 2, "pids_max")
        _require_strict_int_min(self.fsize_mb, 1, "fsize_mb")
        _require_strict_int_min(self.wall_timeout_seconds, 1, "wall_timeout_seconds")

    def to_dict(self) -> dict[str, Any]:
        return {
            "mode": self.mode,
            "require_hard_isolation": self.require_hard_isolation,
            "require_cgroup_limits": self.require_cgroup_limits,
            "require_network_isolation": self.require_network_isolation,
            "require_fs_isolation": self.require_fs_isolation,
            "memory_max_mb": self.memory_max_mb,
            "cpu_seconds": self.cpu_seconds,
            "pids_max": self.pids_max,
            "fsize_mb": self.fsize_mb,
            "wall_timeout_seconds": self.wall_timeout_seconds,
        }


def production_isolation_policy(
    *,
    memory_max_mb: int = 2048,
    cpu_seconds: int = 60,
    pids_max: int = 64,
    fsize_mb: int = 64,
    wall_timeout_seconds: int = 90,
) -> IsolationPolicy:
    """Strict production isolation policy — all `require_*` flags locked True."""
    return IsolationPolicy(
        mode="production",
        require_hard_isolation=True,
        require_cgroup_limits=True,
        require_network_isolation=True,
        require_fs_isolation=True,
        memory_max_mb=memory_max_mb,
        cpu_seconds=cpu_seconds,
        pids_max=pids_max,
        fsize_mb=fsize_mb,
        wall_timeout_seconds=wall_timeout_seconds,
    )


def development_isolation_policy(
    *,
    require_hard_isolation: bool = False,
    require_cgroup_limits: bool = False,
    require_network_isolation: bool = False,
    require_fs_isolation: bool = False,
    memory_max_mb: int = 2048,
    cpu_seconds: int = 60,
    pids_max: int = 64,
    fsize_mb: int = 64,
    wall_timeout_seconds: int = 90,
) -> IsolationPolicy:
    """Explicit non-production isolation policy (never satisfies production readiness)."""
    return IsolationPolicy(
        mode="development",
        require_hard_isolation=require_hard_isolation,
        require_cgroup_limits=require_cgroup_limits,
        require_network_isolation=require_network_isolation,
        require_fs_isolation=require_fs_isolation,
        memory_max_mb=memory_max_mb,
        cpu_seconds=cpu_seconds,
        pids_max=pids_max,
        fsize_mb=fsize_mb,
        wall_timeout_seconds=wall_timeout_seconds,
    )


@dataclass(frozen=True)
class IsolationReceipt:
    """Honest structured record of requested, available, and enforced isolation."""

    requested_isolation: dict[str, Any]
    available_isolation: dict[str, Any]
    enforced_isolation: dict[str, bool]
    sandbox_status: str  # "enforced" | "unavailable" | "not_requested"
    reason: str | None = None
    note: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "requested_isolation": dict(self.requested_isolation),
            "available_isolation": dict(self.available_isolation),
            "enforced_isolation": dict(self.enforced_isolation),
            "sandbox_status": self.sandbox_status,
            "reason": self.reason,
            "note": self.note,
        }


def evaluate_isolation_policy(
    policy: IsolationPolicy | None,
    caps: Mapping[str, Any] | None = None,
) -> IsolationReceipt:
    """Evaluate `policy` against observed host capabilities without degrading."""
    observed = dict(caps) if caps is not None else probe_sandbox_capabilities()
    avail = {
        "bwrap": observed.get("bwrap") is True,
        "unshare": observed.get("unshare") is True,
        "systemd_run_cgroup_v2": observed.get("systemd_run_cgroup_v2") is True,
        "rlimit_cpu": observed.get("rlimit_cpu") is True,
        "rlimit_fsize": observed.get("rlimit_fsize") is True,
        "hard_network_isolation": observed.get("hard_network_isolation") is True,
        "hard_fs_isolation": observed.get("hard_fs_isolation") is True,
        "hard_cgroup_limits": observed.get("hard_cgroup_limits") is True,
    }
    if policy is None:
        return IsolationReceipt(
            requested_isolation={"mode": "unspecified", "require_hard_isolation": False, "require_cgroup_limits": False},
            available_isolation=avail,
            enforced_isolation={
                "bwrap": False,
                "pid_namespace": False,
                "network_namespace": False,
                "fs_isolation": False,
                "systemd_run_cgroup_v2": False,
                "rlimit_cpu": False,
                "rlimit_fsize": False,
            },
            sandbox_status="not_requested",
            reason=None,
            note=SKIPPED_LIVE_TEST_NOTE,
        )

    req = policy.to_dict()
    needs_hard = bool(
        policy.require_hard_isolation
        or policy.require_network_isolation
        or policy.require_fs_isolation
    )
    missing: list[str] = []
    if policy.require_hard_isolation and not avail["bwrap"]:
        missing.append("bwrap")
    if policy.require_network_isolation and not avail["hard_network_isolation"]:
        missing.append("hard_network_isolation")
    if policy.require_fs_isolation and not avail["hard_fs_isolation"]:
        missing.append("hard_fs_isolation")
    if policy.require_cgroup_limits and not avail["hard_cgroup_limits"]:
        missing.append("cgroup_v2_limits_unavailable")

    if missing:
        return IsolationReceipt(
            requested_isolation=req,
            available_isolation=avail,
            enforced_isolation={
                "bwrap": False,
                "pid_namespace": False,
                "network_namespace": False,
                "fs_isolation": False,
                "systemd_run_cgroup_v2": False,
                "rlimit_cpu": False,
                "rlimit_fsize": False,
            },
            sandbox_status="unavailable",
            reason=", ".join(missing),
            note=SKIPPED_LIVE_TEST_NOTE,
        )

    if not needs_hard and not policy.require_cgroup_limits:
        return IsolationReceipt(
            requested_isolation=req,
            available_isolation=avail,
            enforced_isolation={
                "bwrap": False,
                "pid_namespace": False,
                "network_namespace": False,
                "fs_isolation": False,
                "systemd_run_cgroup_v2": False,
                "rlimit_cpu": False,
                "rlimit_fsize": False,
            },
            sandbox_status="not_requested",
            reason=None,
            note=SKIPPED_LIVE_TEST_NOTE,
        )

    return IsolationReceipt(
        requested_isolation=req,
        available_isolation=avail,
        enforced_isolation={
            "bwrap": avail["bwrap"],
            "pid_namespace": avail["bwrap"],
            "network_namespace": avail["hard_network_isolation"],
            "fs_isolation": avail["hard_fs_isolation"],
            "systemd_run_cgroup_v2": avail["hard_cgroup_limits"],
            "rlimit_cpu": avail["rlimit_cpu"],
            "rlimit_fsize": avail["rlimit_fsize"],
        },
        sandbox_status="enforced",
        reason=None,
        note=None,
    )


@dataclass(frozen=True)
class SandboxResult:
    """Structured result of an isolated CPU command execution."""

    status: str  # "completed" | "failed" | "timeout" | "unavailable" | "rejected"
    executed: bool
    returncode: int | None
    stdout: str
    stderr: str
    command: tuple[str, ...]
    isolation_used: dict[str, bool]
    reason: str | None = None
    isolation_receipt: IsolationReceipt | None = None


def _validate_relative_work_path(rel_path: str) -> str:
    if not isinstance(rel_path, str) or not rel_path:
        raise ValueError("workdir_files path must be a non-empty string.")
    if "\x00" in rel_path or "\\" in rel_path or rel_path.startswith("/"):
        raise ValueError(f"Unsafe workdir_files path rejected: {rel_path!r}.")
    parts = rel_path.split("/")
    if any(p in ("", ".", "..") for p in parts):
        raise ValueError(f"Traversal/non-canonical workdir_files path rejected: {rel_path!r}.")
    return "/".join(parts)


def _check_forbidden_bind_path(path: str, label: str) -> None:
    for pref in _FORBIDDEN_BIND_PREFIXES:
        if path == pref or path.startswith(pref + "/"):
            raise ValueError(f"Forbidden sensitive bind path rejected ({label}): {path!r}.")
    for sub in _FORBIDDEN_BIND_SUBSTRINGS:
        if sub in path:
            raise ValueError(f"Forbidden sensitive bind path segment rejected ({label}): {path!r}.")


def _validate_extra_ro_bind(raw_path: str) -> str:
    if not isinstance(raw_path, str) or not raw_path.startswith("/"):
        raise ValueError(f"extra_ro_binds entry must be an absolute path: {raw_path!r}.")
    if "\x00" in raw_path:
        raise ValueError("NUL byte rejected in extra_ro_binds.")
    norm = os.path.normpath(raw_path)
    _check_forbidden_bind_path(norm, "normalized")
    real = os.path.realpath(raw_path)
    _check_forbidden_bind_path(real, "realpath")
    return real


def _validate_trusted_toolchain_bind(raw_src: str, raw_dst: str) -> tuple[str, str]:
    """Validate an internal read-only toolchain mount mapped strictly under `/opt/`."""
    if not isinstance(raw_src, str) or not raw_src.startswith("/") or "\x00" in raw_src:
        raise ValueError(f"trusted_toolchain_binds source must be an absolute path: {raw_src!r}.")
    if not isinstance(raw_dst, str) or not raw_dst.startswith("/opt/") or "\x00" in raw_dst:
        raise ValueError(f"trusted_toolchain_binds target must live under /opt/: {raw_dst!r}.")
    dst_norm = os.path.normpath(raw_dst)
    if not dst_norm.startswith("/opt/") or dst_norm == "/opt":
        raise ValueError(f"trusted_toolchain_binds target escaped /opt/: {raw_dst!r}.")

    norm_src = os.path.normpath(raw_src)
    real_src = os.path.realpath(raw_src)
    if not os.path.exists(real_src):
        raise ValueError(f"trusted_toolchain_binds source does not exist: {real_src!r}.")
    for candidate in (norm_src, real_src):
        if candidate == "/":
            raise ValueError("Mounting '/' as a toolchain bind is forbidden.")
        for sub in _FORBIDDEN_BIND_SUBSTRINGS:
            if sub in candidate:
                raise ValueError(f"Forbidden sensitive segment in toolchain bind: {candidate!r}.")
        for pref in ("/root", "/etc/shadow", "/etc/gshadow", "/var/run", "/run/docker.sock"):
            if candidate == pref or candidate.startswith(pref + "/"):
                raise ValueError(f"Forbidden sensitive prefix in toolchain bind: {candidate!r}.")
        if candidate == "/home" or candidate.startswith("/home/"):
            if not _TRUSTED_HOME_TOOLCHAIN_RE.match(candidate):
                raise ValueError(
                    f"Home-directory toolchain bind outside narrow .elan/toolchains or "
                    f".cache/rtz-bean-lean rejected: {candidate!r}."
                )
    return real_src, dst_norm


def _probe_bwrap(bwrap_bin: str | None) -> bool:
    if not bwrap_bin:
        return False
    cmd = _bwrap_sys_mounts()
    argv = [bwrap_bin, "--unshare-all", "--die-with-parent", *cmd,
            "--tmpfs", "/tmp", "--proc", "/proc", "--dev", "/dev",
            "--chdir", "/tmp", "--clearenv", "--setenv", "PATH", "/usr/bin:/bin",
            "/usr/bin/true"]
    try:
        proc = subprocess.run(argv, capture_output=True, text=True, timeout=5, check=False)
        return proc.returncode == 0
    except (OSError, subprocess.TimeoutExpired):
        return False


def _probe_unshare(unshare_bin: str | None) -> bool:
    if not unshare_bin:
        return False
    try:
        proc = subprocess.run(
            [unshare_bin, "-Urn", "/usr/bin/true"],
            capture_output=True, text=True, timeout=5, check=False,
        )
        return proc.returncode == 0
    except (OSError, subprocess.TimeoutExpired):
        return False


def _probe_systemd_run(systemd_run_bin: str | None) -> bool:
    if not systemd_run_bin:
        return False
    try:
        proc = subprocess.run(
            [systemd_run_bin, "--user", "--scope", "-q", "-p", "MemoryMax=64M", "-p", "TasksMax=16", "/usr/bin/true"],
            capture_output=True, text=True, timeout=5, check=False,
        )
        return proc.returncode == 0
    except (OSError, subprocess.TimeoutExpired):
        return False


def _bwrap_sys_mounts() -> list[str]:
    """Build minimal read-only system mounts handling usr-merge symlinks cleanly."""
    args: list[str] = ["--ro-bind", "/usr", "/usr"]
    for path in ("/bin", "/sbin", "/lib", "/lib64"):
        if os.path.islink(path):
            args.extend(["--symlink", os.readlink(path), path])
        elif os.path.isdir(path):
            args.extend(["--ro-bind", path, path])
    return args


def probe_sandbox_capabilities() -> dict[str, Any]:
    """Honest runtime probe of OS isolation primitives available on this host."""
    bwrap_bin = shutil.which("bwrap") or ("/usr/bin/bwrap" if os.path.isfile("/usr/bin/bwrap") else None)
    unshare_bin = shutil.which("unshare") or ("/usr/bin/unshare" if os.path.isfile("/usr/bin/unshare") else None)
    systemd_bin = shutil.which("systemd-run") or ("/usr/bin/systemd-run" if os.path.isfile("/usr/bin/systemd-run") else None)

    bwrap_ok = _probe_bwrap(bwrap_bin)
    unshare_ok = _probe_unshare(unshare_bin)
    systemd_ok = _probe_systemd_run(systemd_bin)

    return {
        "bwrap": bwrap_ok,
        "bwrap_path": bwrap_bin if bwrap_ok else None,
        "unshare": unshare_ok,
        "unshare_path": unshare_bin if unshare_ok else None,
        "systemd_run_cgroup_v2": systemd_ok,
        "systemd_run_path": systemd_bin if systemd_ok else None,
        "rlimit_cpu": hasattr(resource, "RLIMIT_CPU"),
        "rlimit_fsize": hasattr(resource, "RLIMIT_FSIZE"),
        "hard_network_isolation": bwrap_ok,
        "hard_fs_isolation": bwrap_ok,
        "hard_cgroup_limits": systemd_ok,
    }


REMAINING_STAGE1_SANDBOX_REQUIREMENTS: tuple[str, ...] = (
    "dedicated_non_runner_verification_host",
    "resource_limits_verified_on_prod_host",
    "network_isolation_verified_on_prod_host",
    "filesystem_isolation_verified_on_prod_host",
    "process_cleanup_verified_on_prod_host",
)


def sandbox_assurance_summary(
    *,
    unit_tests_passed: bool | None = None,
    live_isolation_verified: bool | None = None,
    caps: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    """Return an explicit 4-state sandbox assurance summary without fabricating verification.

    Separates:
    1. ``sandbox_implementation_present`` (code exists in repo)
    2. ``sandbox_unit_tests_passed`` (explicitly passed or ``None`` when unverified)
    3. ``live_isolation_demonstrated`` (explicit live verification, else live OS primitive probe;
       ``live_isolation_test_passed`` stays ``None`` unless explicitly verified)
    4. ``production_host_approved`` (always ``False`` for dev/audit hosts)
    """
    if unit_tests_passed is not None and type(unit_tests_passed) is not bool:
        raise ValueError("unit_tests_passed must be a strict bool or None.")
    if live_isolation_verified is not None and type(live_isolation_verified) is not bool:
        raise ValueError("live_isolation_verified must be a strict bool or None.")

    probed = dict(probe_sandbox_capabilities() if caps is None else caps)
    os_primitives_ready = (
        probed.get("bwrap") is True
        and probed.get("systemd_run_cgroup_v2") is True
        and probed.get("hard_network_isolation") is True
        and probed.get("hard_fs_isolation") is True
        and probed.get("hard_cgroup_limits") is True
    )
    if live_isolation_verified is not None:
        live_demo = live_isolation_verified
        live_test_passed: bool | None = live_isolation_verified
        live_basis = "explicit_live_isolation_verification"
    else:
        live_demo = os_primitives_ready
        live_test_passed = None
        live_basis = "os_primitives_live_probe"

    return {
        "sandbox_implementation_present": True,
        "sandbox_unit_tests_passed": unit_tests_passed,
        "live_isolation_demonstrated": live_demo,
        "live_isolation_test_passed": live_test_passed,
        "live_isolation_basis": live_basis,
        "os_primitives_available": probed,
        "os_primitives_ready": os_primitives_ready,
        "production_host_approved": False,
        "remaining_stage1_requirements": list(REMAINING_STAGE1_SANDBOX_REQUIREMENTS),
    }


def build_sandbox_command(
    cmd: Sequence[str],
    *,
    workdir: Path,
    bwrap_path: str = "/usr/bin/bwrap",
    systemd_run_path: str | None = "/usr/bin/systemd-run",
    memory_max_mb: int = 512,
    tasks_max: int = 32,
    extra_ro_binds: Sequence[str] = (),
    trusted_toolchain_binds: Sequence[tuple[str, str]] = (),
    extra_env: Mapping[str, str] | None = None,
) -> list[str]:
    """Construct the exact `systemd-run` + `bwrap` argv without executing it."""
    if not cmd or not all(isinstance(a, str) and a for a in cmd):
        raise ValueError("cmd must be a non-empty sequence of non-empty strings.")
    _require_strict_int_min(memory_max_mb, 16, "memory_max_mb")
    _require_strict_int_min(tasks_max, 2, "tasks_max")

    argv: list[str] = []
    if systemd_run_path:
        argv.extend([
            systemd_run_path,
            "--user",
            "--scope",
            "-q",
            "-p", f"MemoryMax={int(memory_max_mb)}M",
            "-p", f"TasksMax={int(tasks_max)}",
        ])

    argv.extend([
        bwrap_path,
        "--unshare-all",
        "--die-with-parent",
        *_bwrap_sys_mounts(),
        "--tmpfs", "/tmp",
        "--proc", "/proc",
        "--dev", "/dev",
        "--bind", str(workdir), "/work",
        "--chdir", "/work",
        "--clearenv",
        "--setenv", "PATH", "/usr/bin:/bin",
        "--setenv", "HOME", "/tmp",
    ])

    for raw_bind in extra_ro_binds:
        safe_bind = _validate_extra_ro_bind(raw_bind)
        argv.extend(["--ro-bind", safe_bind, safe_bind])

    for raw_src, raw_dst in trusted_toolchain_binds:
        safe_src, safe_dst = _validate_trusted_toolchain_bind(raw_src, raw_dst)
        argv.extend(["--ro-bind", safe_src, safe_dst])

    if extra_env:
        for k, v in sorted(extra_env.items()):
            if _FORBIDDEN_ENV_RE.search(str(k)):
                raise ValueError(f"Secret-like environment variable forbidden in sandbox: {k!r}.")
            argv.extend(["--setenv", str(k), str(v)])

    argv.extend(["--", *cmd])
    return argv


def _make_rlimit_preexec(cpu_seconds: int, fsize_mb: int):
    fsize_bytes = int(fsize_mb) * 1024 * 1024
    cpu_lim = int(cpu_seconds)

    def _apply() -> None:
        # Avoid RLIMIT_AS / RLIMIT_DATA so Lean 4 virtual address reservations remain intact.
        resource.setrlimit(resource.RLIMIT_CPU, (cpu_lim, cpu_lim))
        resource.setrlimit(resource.RLIMIT_FSIZE, (fsize_bytes, fsize_bytes))

    return _apply


def run_isolated_cpu_command(
    cmd: Sequence[str],
    *,
    workdir_files: Mapping[str, bytes | str] | None = None,
    timeout_seconds: int = 30,
    cpu_seconds: int = 20,
    memory_max_mb: int = 512,
    tasks_max: int = 32,
    fsize_mb: int = 64,
    require_hard_isolation: bool = True,
    require_cgroup_limits: bool | None = None,
    isolation_policy: IsolationPolicy | None = None,
    extra_ro_binds: Sequence[str] = (),
    trusted_toolchain_binds: Sequence[tuple[str, str]] = (),
    extra_env: Mapping[str, str] | None = None,
) -> SandboxResult:
    """Execute a CPU command inside a disposable isolated sandbox (fails closed!)."""
    caps = probe_sandbox_capabilities()

    if isolation_policy is not None:
        if not isinstance(isolation_policy, IsolationPolicy):
            raise ValueError("isolation_policy must be an IsolationPolicy instance or None.")
        eff_policy = isolation_policy
        eff_require_hard = (
            eff_policy.require_hard_isolation
            or eff_policy.require_network_isolation
            or eff_policy.require_fs_isolation
        )
        eff_require_cgroup = eff_policy.require_cgroup_limits
        eff_timeout = eff_policy.wall_timeout_seconds
        eff_cpu = eff_policy.cpu_seconds
        eff_mem = eff_policy.memory_max_mb
        eff_pids = eff_policy.pids_max
        eff_fsize = eff_policy.fsize_mb
    else:
        eff_require_hard = _require_strict_bool(require_hard_isolation, "require_hard_isolation")
        eff_require_cgroup = (
            is_production_isolation_required()
            if require_cgroup_limits is None
            else _require_strict_bool(require_cgroup_limits, "require_cgroup_limits")
        )
        eff_timeout = _require_strict_int_min(timeout_seconds, 1, "timeout_seconds")
        eff_cpu = _require_strict_int_min(cpu_seconds, 1, "cpu_seconds")
        eff_mem = _require_strict_int_min(memory_max_mb, 16, "memory_max_mb")
        eff_pids = _require_strict_int_min(tasks_max, 2, "tasks_max")
        eff_fsize = _require_strict_int_min(fsize_mb, 1, "fsize_mb")
        eff_mode = "production" if (eff_require_hard and eff_require_cgroup) else "development"
        eff_policy = IsolationPolicy(
            mode=eff_mode,
            require_hard_isolation=eff_require_hard,
            require_cgroup_limits=eff_require_cgroup,
            require_network_isolation=eff_require_hard,
            require_fs_isolation=eff_require_hard,
            memory_max_mb=eff_mem,
            cpu_seconds=eff_cpu,
            pids_max=eff_pids,
            fsize_mb=eff_fsize,
            wall_timeout_seconds=eff_timeout,
        )

    avail_map = {
        "bwrap": caps.get("bwrap") is True,
        "unshare": caps.get("unshare") is True,
        "systemd_run_cgroup_v2": caps.get("systemd_run_cgroup_v2") is True,
        "rlimit_cpu": caps.get("rlimit_cpu") is True,
        "rlimit_fsize": caps.get("rlimit_fsize") is True,
        "hard_network_isolation": caps.get("hard_network_isolation") is True,
        "hard_fs_isolation": caps.get("hard_fs_isolation") is True,
        "hard_cgroup_limits": caps.get("hard_cgroup_limits") is True,
    }
    empty_enforced = {
        "bwrap": False,
        "pid_namespace": False,
        "network_namespace": False,
        "fs_isolation": False,
        "systemd_run_cgroup_v2": False,
        "rlimit_cpu": False,
        "rlimit_fsize": False,
    }

    if eff_require_hard and not (avail_map["hard_fs_isolation"] and avail_map["hard_network_isolation"] and avail_map["bwrap"]):
        reason = (
            "Hard namespace/network/filesystem isolation (bwrap) is unavailable; "
            "failing closed because hard isolation is required."
        )
        return SandboxResult(
            status="unavailable",
            executed=False,
            returncode=None,
            stdout="",
            stderr="",
            command=tuple(cmd),
            isolation_used={
                "bwrap": False,
                "systemd_run_cgroup_v2": False,
                "rlimit_cpu": False,
                "rlimit_fsize": False,
            },
            reason=reason,
            isolation_receipt=IsolationReceipt(
                requested_isolation=eff_policy.to_dict(),
                available_isolation=avail_map,
                enforced_isolation=empty_enforced,
                sandbox_status="unavailable",
                reason=reason,
                note=SKIPPED_LIVE_TEST_NOTE,
            ),
        )

    if eff_require_cgroup and not avail_map["hard_cgroup_limits"]:
        reason = "cgroup_v2_limits_unavailable: systemd-run --user cgroups v2 is required but unavailable."
        return SandboxResult(
            status="unavailable",
            executed=False,
            returncode=None,
            stdout="",
            stderr="",
            command=tuple(cmd),
            isolation_used={
                "bwrap": avail_map["bwrap"],
                "systemd_run_cgroup_v2": False,
                "rlimit_cpu": False,
                "rlimit_fsize": False,
            },
            reason=reason,
            isolation_receipt=IsolationReceipt(
                requested_isolation=eff_policy.to_dict(),
                available_isolation=avail_map,
                enforced_isolation=empty_enforced,
                sandbox_status="unavailable",
                reason=reason,
                note=SKIPPED_LIVE_TEST_NOTE,
            ),
        )

    try:
        validated_binds = [_validate_extra_ro_bind(b) for b in extra_ro_binds]
        validated_tc_binds = [_validate_trusted_toolchain_bind(s, d) for s, d in trusted_toolchain_binds]
        validated_files: list[tuple[str, bytes]] = []
        if workdir_files:
            for rel, content in workdir_files.items():
                safe_rel = _validate_relative_work_path(rel)
                raw = content.encode("utf-8") if isinstance(content, str) else bytes(content)
                validated_files.append((safe_rel, raw))
        if extra_env:
            for k in extra_env.keys():
                if _FORBIDDEN_ENV_RE.search(str(k)):
                    raise ValueError(f"Secret-like environment variable forbidden in sandbox: {k!r}.")
    except ValueError as exc:
        return SandboxResult(
            status="rejected",
            executed=False,
            returncode=None,
            stdout="",
            stderr="",
            command=tuple(cmd),
            isolation_used={"bwrap": False, "systemd_run_cgroup_v2": False, "rlimit_cpu": False, "rlimit_fsize": False},
            reason=str(exc),
            isolation_receipt=IsolationReceipt(
                requested_isolation=eff_policy.to_dict(),
                available_isolation=avail_map,
                enforced_isolation=empty_enforced,
                sandbox_status="unavailable",
                reason=str(exc),
                note=SKIPPED_LIVE_TEST_NOTE,
            ),
        )

    use_bwrap = avail_map["bwrap"]
    use_systemd = use_bwrap and avail_map["systemd_run_cgroup_v2"]
    isolation_used = {
        "bwrap": use_bwrap,
        "systemd_run_cgroup_v2": use_systemd,
        "rlimit_cpu": True,
        "rlimit_fsize": True,
    }
    enforced_receipt = IsolationReceipt(
        requested_isolation=eff_policy.to_dict(),
        available_isolation=avail_map,
        enforced_isolation={
            "bwrap": use_bwrap,
            "pid_namespace": use_bwrap,
            "network_namespace": use_bwrap,
            "fs_isolation": use_bwrap,
            "systemd_run_cgroup_v2": use_systemd,
            "rlimit_cpu": True,
            "rlimit_fsize": True,
        },
        sandbox_status="enforced" if use_bwrap else "not_requested",
        reason=None,
        note=None if (use_bwrap and eff_policy.mode == "production") else SKIPPED_LIVE_TEST_NOTE,
    )

    with tempfile.TemporaryDirectory(prefix="rtz_sandbox_") as td:
        workdir = Path(td)
        for safe_rel, raw in validated_files:
            dest = workdir / safe_rel
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(raw)

        if use_bwrap:
            argv = build_sandbox_command(
                cmd,
                workdir=workdir,
                bwrap_path=str(caps["bwrap_path"]),
                systemd_run_path=str(caps["systemd_run_path"]) if use_systemd else None,
                memory_max_mb=eff_mem,
                tasks_max=eff_pids,
                extra_ro_binds=validated_binds,
                trusted_toolchain_binds=validated_tc_binds,
                extra_env=extra_env,
            )
            child_cwd: Path | None = None
            child_env: dict[str, str] | None = None
        else:
            # Reachable ONLY when require_hard_isolation=False!
            argv = list(cmd)
            child_cwd = workdir
            child_env = {"PATH": "/usr/bin:/bin", "HOME": str(workdir)}
            if extra_env:
                child_env.update({str(k): str(v) for k, v in extra_env.items()})

        try:
            proc = subprocess.run(
                argv,
                cwd=child_cwd,
                env=child_env,
                capture_output=True,
                text=True,
                timeout=eff_timeout,
                preexec_fn=_make_rlimit_preexec(eff_cpu, eff_fsize),
                check=False,
            )
        except subprocess.TimeoutExpired as exc:
            return SandboxResult(
                status="timeout",
                executed=True,
                returncode=None,
                stdout=(exc.stdout.decode("utf-8", errors="replace") if isinstance(exc.stdout, bytes) else (exc.stdout or "")),
                stderr=(exc.stderr.decode("utf-8", errors="replace") if isinstance(exc.stderr, bytes) else (exc.stderr or "")),
                command=tuple(argv),
                isolation_used=isolation_used,
                reason=f"Command timed out after {eff_timeout}s and was terminated.",
                isolation_receipt=enforced_receipt,
            )
        except OSError as exc:
            return SandboxResult(
                status="failed",
                executed=False,
                returncode=None,
                stdout="",
                stderr=str(exc),
                command=tuple(argv),
                isolation_used=isolation_used,
                reason=f"Failed to launch sandboxed command: {exc}",
                isolation_receipt=enforced_receipt,
            )

    return SandboxResult(
        status="completed" if proc.returncode == 0 else "failed",
        executed=True,
        returncode=proc.returncode,
        stdout=proc.stdout,
        stderr=proc.stderr,
        command=tuple(argv),
        isolation_used=isolation_used,
        reason=None if proc.returncode == 0 else f"Sandboxed process exited with code {proc.returncode}.",
        isolation_receipt=enforced_receipt,
    )
