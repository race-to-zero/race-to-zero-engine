# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Deterministic offline SBOM and supply-chain pin checker for Race to Zero.

Pure Python standard library (zero network calls, zero timestamps, zero random UUIDs).

Usage:
    python3 -m tools.sbom --check
    python3 -m tools.sbom --format cyclonedx --include-site
    python3 -m tools.sbom --format json
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
import tomllib
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_SITE_ROOT = REPO_ROOT.parent / "race-to-zero.github.io"

_SHA40_RE = re.compile(r"^[0-9a-f]{40}$")
_USES_LINE_RE = re.compile(r"^\s*(?:-\s*)?uses:\s*([^\s#]+)")


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def scan_workflow_action_pins(workflows_dir: Path, *, repo_label: str) -> dict[str, Any]:
    """Scan all GitHub Actions workflow files for `uses:` pins.

    Every external action MUST be pinned to a full 40-char lowercase hex commit SHA.
    """
    pins: list[dict[str, Any]] = []
    violations: list[dict[str, Any]] = []
    if not workflows_dir.is_dir():
        return {"repo": repo_label, "present": False, "pins": pins, "violations": violations}

    files = sorted(
        list(workflows_dir.glob("*.yml")) + list(workflows_dir.glob("*.yaml"))
    )
    for wf in files:
        text = wf.read_text(encoding="utf-8")
        for lineno, line in enumerate(text.splitlines(), start=1):
            stripped = line.lstrip()
            if stripped.startswith("#"):
                continue
            m = _USES_LINE_RE.match(line)
            if not m:
                continue
            raw_ref = m.group(1).strip().strip('"').strip("'")
            if raw_ref.startswith("./"):
                pins.append(
                    {
                        "repo": repo_label,
                        "file": wf.name,
                        "line": lineno,
                        "action": raw_ref,
                        "ref": "local",
                        "pinned_sha40": True,
                        "kind": "local",
                    }
                )
                continue

            if "@" not in raw_ref:
                entry = {
                    "repo": repo_label,
                    "file": wf.name,
                    "line": lineno,
                    "action": raw_ref,
                    "ref": "",
                    "pinned_sha40": False,
                    "kind": "external",
                    "reason": "Missing @<40-char-sha> pin",
                }
                pins.append(entry)
                violations.append(entry)
                continue

            action_name, ref = raw_ref.rsplit("@", 1)
            is_sha40 = bool(_SHA40_RE.match(ref)) and not action_name.startswith("docker://")
            entry = {
                "repo": repo_label,
                "file": wf.name,
                "line": lineno,
                "action": action_name,
                "ref": ref,
                "pinned_sha40": is_sha40,
                "kind": "docker" if action_name.startswith("docker://") else "external",
            }
            pins.append(entry)
            if not is_sha40:
                entry["reason"] = (
                    "Docker image requires digest pin"
                    if action_name.startswith("docker://")
                    else f"Floating or non-SHA40 ref {ref!r} rejected"
                )
                violations.append(entry)

    return {"repo": repo_label, "present": True, "pins": pins, "violations": violations}


def _collect_python_inventory(repo_root: Path) -> dict[str, Any]:
    pyproject = repo_root / "pyproject.toml"
    if not pyproject.is_file():
        return {"present": False}
    data = tomllib.loads(pyproject.read_text(encoding="utf-8"))
    project = data.get("project", {})
    build_sys = data.get("build-system", {})
    return {
        "present": True,
        "file_sha256": _sha256_file(pyproject),
        "package_name": project.get("name"),
        "package_version": project.get("version"),
        "requires_python": project.get("requires-python"),
        "build_requires": sorted(build_sys.get("requires", [])),
        "dependencies": sorted(project.get("dependencies", [])),
        "optional_dependencies": {
            k: sorted(v) for k, v in sorted(project.get("optional-dependencies", {}).items())
        },
    }


def _collect_site_node_inventory(site_root: Path) -> dict[str, Any]:
    pkg_json_path = site_root / "package.json"
    lock_path = site_root / "package-lock.json"
    if not site_root.is_dir() or not pkg_json_path.is_file():
        return {"present": False, "status": "sibling_site_not_present"}
    pkg_json = json.loads(pkg_json_path.read_text(encoding="utf-8"))
    direct_deps = dict(sorted(pkg_json.get("dependencies", {}).items()))
    direct_dev_deps = dict(sorted(pkg_json.get("devDependencies", {}).items()))
    resolved: dict[str, str] = {}
    lock_sha: str | None = None
    lock_version: int | None = None
    if lock_path.is_file():
        lock_sha = _sha256_file(lock_path)
        lock = json.loads(lock_path.read_text(encoding="utf-8"))
        lock_version = lock.get("lockfileVersion")
        packages = lock.get("packages", {})
        for dep in sorted(set(direct_deps) | set(direct_dev_deps)):
            key = f"node_modules/{dep}"
            if key in packages and "version" in packages[key]:
                resolved[dep] = str(packages[key]["version"])
    return {
        "present": True,
        "status": "pinned_lockfile" if lock_sha else "missing_lockfile",
        "node_engine": pkg_json.get("engines", {}).get("node"),
        "package_json_sha256": _sha256_file(pkg_json_path),
        "lockfile_version": lock_version,
        "package_lock_sha256": lock_sha,
        "direct_dependencies": direct_deps,
        "direct_dev_dependencies": direct_dev_deps,
        "resolved_direct_versions": resolved,
    }


def build_inventory(
    repo_root: Path = REPO_ROOT,
    *,
    include_site: bool = True,
    site_root: Path | None = None,
) -> dict[str, Any]:
    """Build deterministic offline supply-chain inventory across pinned repo files."""
    pins_path = repo_root / "checkers" / "bean" / "upstream_pins.json"
    pins_data = json.loads(pins_path.read_text(encoding="utf-8")) if pins_path.is_file() else {}
    lean_tc_path = repo_root / "checkers" / "lean" / "lean-toolchain"
    lean_tc = lean_tc_path.read_text(encoding="utf-8").strip() if lean_tc_path.is_file() else None

    bean = pins_data.get("bean", {})
    cubeans = pins_data.get("cubeans", {})

    eng_wf = scan_workflow_action_pins(
        repo_root / ".github" / "workflows",
        repo_label="race-to-zero-engine",
    )
    resolved_site = DEFAULT_SITE_ROOT if site_root is None else Path(site_root)
    if include_site and resolved_site.is_dir():
        site_wf = scan_workflow_action_pins(
            resolved_site / ".github" / "workflows",
            repo_label="race-to-zero.github.io",
        )
        node_inv = _collect_site_node_inventory(resolved_site)
    else:
        site_wf = {"repo": "race-to-zero.github.io", "present": False, "pins": [], "violations": []}
        node_inv = {"present": False, "status": "skipped_or_not_present"}

    submissions_root = repo_root.parent / "open-algorithm-agents"
    if not submissions_root.is_dir():
        submissions_root = repo_root.parent / "submissions"
    if submissions_root.is_dir():
        sub_wf = scan_workflow_action_pins(
            submissions_root / ".github" / "workflows",
            repo_label="submissions",
        )
    else:
        sub_wf = {"repo": "submissions", "present": False, "pins": [], "violations": []}

    all_violations = list(eng_wf["violations"]) + list(site_wf["violations"]) + list(sub_wf["violations"])
    return {
        "schema_version": "rtz-sbom-inventory-v1",
        "bean": {
            "repository": bean.get("repository"),
            "url": bean.get("url"),
            "pypi_package": bean.get("pypi_package"),
            "pypi_version": bean.get("pypi_version"),
            "commit": bean.get("commit"),
            "license": bean.get("license"),
            "required_lean_toolchain": bean.get("required_lean_toolchain"),
        },
        "cubeans": {
            "repository": cubeans.get("repository"),
            "url": cubeans.get("url"),
            "pypi_package": cubeans.get("pypi_package"),
            "pypi_version": cubeans.get("pypi_version"),
            "commit": cubeans.get("commit"),
            "license": cubeans.get("license"),
            "install_status": cubeans.get("install_status"),
        },
        "lean": {
            "checker_toolchain": lean_tc,
            "bean_strict_v1_required_toolchain": bean.get("required_lean_toolchain"),
            "version_gap": (
                lean_tc is not None
                and bean.get("required_lean_toolchain") is not None
                and lean_tc != bean.get("required_lean_toolchain")
            ),
        },
        "python": _collect_python_inventory(repo_root),
        "node": node_inv,
        "gpu_toolchains": {
            "status": "not_installed_or_disabled_cpu_pilot",
            "cuda_version": None,
            "pytorch_gpu_version": None,
            "notes": "CPU-only pilot; no GPU drivers or CUDA kernels installed or executed.",
        },
        "github_actions": {
            "open_algorithm_agents": eng_wf,
            "race_to_zero_github_io": site_wf,
            "submissions": sub_wf,
            "total_pins": len(eng_wf["pins"]) + len(site_wf["pins"]) + len(sub_wf["pins"]),
            "violations": all_violations,
        },
    }


def _cdx_license(spdx: str | None) -> list[dict[str, Any]]:
    if not spdx:
        return []
    return [{"license": {"id": spdx}}]


def build_cyclonedx_sbom(inventory: dict[str, Any]) -> dict[str, Any]:
    """Convert inventory dict into a deterministic CycloneDX 1.5 JSON document.

    Omits timestamps and random serialNumber UUIDs so repeated runs are byte-identical.
    """
    components: list[dict[str, Any]] = []

    bean = inventory["bean"]
    if bean.get("pypi_package"):
        comp: dict[str, Any] = {
            "type": "library",
            "name": str(bean["pypi_package"]),
            "version": str(bean.get("pypi_version") or "unknown"),
            "purl": f"pkg:pypi/{bean['pypi_package']}@{bean.get('pypi_version')}",
            "licenses": _cdx_license(bean.get("license")),
            "properties": [
                {"name": "rtz:repository", "value": str(bean.get("repository") or "")},
                {"name": "rtz:commit_sha", "value": str(bean.get("commit") or "")},
                {"name": "rtz:required_lean", "value": str(bean.get("required_lean_toolchain") or "")},
            ],
        }
        components.append(comp)

    cubeans = inventory["cubeans"]
    if cubeans.get("pypi_package"):
        components.append(
            {
                "type": "library",
                "name": str(cubeans["pypi_package"]),
                "version": str(cubeans.get("pypi_version") or "unknown"),
                "purl": f"pkg:pypi/{cubeans['pypi_package']}@{cubeans.get('pypi_version')}",
                "licenses": _cdx_license(cubeans.get("license")),
                "properties": [
                    {"name": "rtz:repository", "value": str(cubeans.get("repository") or "")},
                    {"name": "rtz:commit_sha", "value": str(cubeans.get("commit") or "")},
                    {"name": "rtz:install_status", "value": str(cubeans.get("install_status") or "")},
                ],
            }
        )

    lean = inventory["lean"]
    if lean.get("checker_toolchain"):
        components.append(
            {
                "type": "application",
                "name": "lean4-checker-toolchain",
                "version": str(lean["checker_toolchain"]),
                "properties": [
                    {
                        "name": "rtz:bean_strict_v1_required",
                        "value": str(lean.get("bean_strict_v1_required_toolchain") or ""),
                    },
                    {"name": "rtz:version_gap", "value": str(bool(lean.get("version_gap"))).lower()},
                ],
            }
        )

    py = inventory["python"]
    if py.get("present"):
        components.append(
            {
                "type": "platform",
                "name": "python-runtime",
                "version": str(py.get("requires_python") or "unknown"),
                "properties": [
                    {"name": "rtz:pyproject_sha256", "value": str(py.get("file_sha256") or "")},
                ],
            }
        )

    node = inventory["node"]
    if node.get("present"):
        components.append(
            {
                "type": "platform",
                "name": "node-runtime",
                "version": str(node.get("node_engine") or "unknown"),
                "properties": [
                    {
                        "name": "rtz:package_lock_sha256",
                        "value": str(node.get("package_lock_sha256") or ""),
                    },
                ],
            }
        )
        for dep, ver in sorted(node.get("resolved_direct_versions", {}).items()):
            components.append(
                {
                    "type": "library",
                    "name": dep,
                    "version": ver,
                    "purl": f"pkg:npm/{dep.replace('@', '%40')}@{ver}",
                    "scope": "required" if dep in node.get("direct_dependencies", {}) else "optional",
                }
            )

    # Deduplicate GitHub Action pins deterministically
    seen_actions: set[tuple[str, str]] = set()
    for section_key in ("open_algorithm_agents", "race_to_zero_github_io"):
        sec = inventory["github_actions"][section_key]
        for pin in sec["pins"]:
            if pin["kind"] == "local":
                continue
            key = (pin["action"], pin["ref"])
            if key in seen_actions:
                continue
            seen_actions.add(key)
            components.append(
                {
                    "type": "application",
                    "name": f"github-action/{pin['action']}",
                    "version": pin["ref"],
                    "properties": [
                        {"name": "rtz:pinned_sha40", "value": str(pin["pinned_sha40"]).lower()},
                        {"name": "rtz:kind", "value": pin["kind"]},
                    ],
                }
            )

    components.append(
        {
            "type": "platform",
            "name": "gpu-toolchain",
            "version": str(inventory["gpu_toolchains"]["status"]),
        }
    )

    components.sort(key=lambda c: (c["type"], c["name"], c["version"]))
    return {
        "bomFormat": "CycloneDX",
        "specVersion": "1.5",
        "version": 1,
        "metadata": {
            "component": {
                "type": "application",
                "name": "race-to-zero-core",
                "version": str(py.get("package_version") or "0.1.0"),
                "licenses": [{"license": {"id": "Apache-2.0"}}],
            }
        },
        "components": components,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Deterministic offline SBOM generator and GitHub Actions SHA-pin checker."
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Fail closed if any external GitHub Action lacks a 40-char SHA pin or output is non-deterministic.",
    )
    parser.add_argument(
        "--format",
        choices=("cyclonedx", "json"),
        default="cyclonedx",
        help="Output format (default: cyclonedx).",
    )
    parser.add_argument(
        "--include-site",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="Include sibling race-to-zero.github.io repo if present (default: enabled).",
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=REPO_ROOT,
        help="Engineering repository root.",
    )
    parser.add_argument(
        "--site-root",
        type=Path,
        default=DEFAULT_SITE_ROOT,
        help="Sibling website repository root.",
    )
    args = parser.parse_args(argv)

    inv = build_inventory(
        args.repo_root,
        include_site=args.include_site,
        site_root=args.site_root,
    )
    sbom_a = json.dumps(build_cyclonedx_sbom(inv), indent=2, sort_keys=True) + "\n"
    sbom_b = json.dumps(build_cyclonedx_sbom(inv), indent=2, sort_keys=True) + "\n"

    if args.check:
        violations = inv["github_actions"]["violations"]
        if sbom_a != sbom_b:
            print("SBOM CHECK FAIL: CycloneDX output was not deterministic", file=sys.stderr)
            return 1
        if violations:
            print("SBOM CHECK FAIL: unpinned external GitHub Actions detected:", file=sys.stderr)
            for v in violations:
                print(
                    f"  {v['repo']}/.github/workflows/{v['file']}:{v['line']}: {v['action']}@{v['ref']} ({v.get('reason')})",
                    file=sys.stderr,
                )
            return 1
        eng_count = len(inv["github_actions"]["open_algorithm_agents"]["pins"])
        site_sec = inv["github_actions"]["race_to_zero_github_io"]
        site_info = f"{len(site_sec['pins'])} site pins" if site_sec["present"] else "site absent"
        sub_sec = inv["github_actions"]["submissions"]
        sub_info = f" + {len(sub_sec['pins'])} submissions pins" if sub_sec["present"] else ""
        node_info = (
            f"node={inv['node']['node_engine']}"
            if inv["node"]["present"]
            else "node=skipped"
        )
        print(
            f"SBOM CHECK PASS: lean={inv['lean']['checker_toolchain']} "
            f"(bean_req={inv['lean']['bean_strict_v1_required_toolchain']}), "
            f"bean={inv['bean']['pypi_version']}, "
            f"cubeans={inv['cubeans']['pypi_version']}, "
            f"actions={eng_count} eng pins + {site_info}{sub_info} (0 unpinned), "
            f"{node_info}, gpu={inv['gpu_toolchains']['status']}"
        )
        return 0

    if args.format == "cyclonedx":
        sys.stdout.write(sbom_a)
    else:
        sys.stdout.write(json.dumps(inv, indent=2, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
