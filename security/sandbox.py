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
    if memory_max_mb < 16 or tasks_max < 2:
        raise ValueError("memory_max_mb must be >= 16 and tasks_max must be >= 2.")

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
    extra_ro_binds: Sequence[str] = (),
    trusted_toolchain_binds: Sequence[tuple[str, str]] = (),
    extra_env: Mapping[str, str] | None = None,
) -> SandboxResult:
    """Execute a CPU command inside a disposable isolated sandbox (fails closed!)."""
    caps = probe_sandbox_capabilities()
    eff_require_cgroup = (
        is_production_isolation_required()
        if require_cgroup_limits is None
        else bool(require_cgroup_limits)
    )

    if require_hard_isolation and not (caps["hard_fs_isolation"] and caps["hard_network_isolation"]):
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
            reason=(
                "Hard namespace/network/filesystem isolation (bwrap) is unavailable; "
                "failing closed because require_hard_isolation=True."
            ),
        )

    if eff_require_cgroup and not caps["hard_cgroup_limits"]:
        return SandboxResult(
            status="unavailable",
            executed=False,
            returncode=None,
            stdout="",
            stderr="",
            command=tuple(cmd),
            isolation_used={
                "bwrap": bool(caps["bwrap"]),
                "systemd_run_cgroup_v2": False,
                "rlimit_cpu": False,
                "rlimit_fsize": False,
            },
            reason="cgroup_v2_limits_unavailable: systemd-run --user cgroups v2 is required but unavailable.",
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
        )

    use_bwrap = bool(caps["bwrap"])
    use_systemd = bool(use_bwrap and caps["systemd_run_cgroup_v2"])
    isolation_used = {
        "bwrap": use_bwrap,
        "systemd_run_cgroup_v2": use_systemd,
        "rlimit_cpu": True,
        "rlimit_fsize": True,
    }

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
                memory_max_mb=memory_max_mb,
                tasks_max=tasks_max,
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
                timeout=timeout_seconds,
                preexec_fn=_make_rlimit_preexec(cpu_seconds, fsize_mb),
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
                reason=f"Command timed out after {timeout_seconds}s and was terminated.",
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
    )
