# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Content-addressed offline dependency manifest generator & fail-closed verifier.

CLI:
    python3 -m tools.offline_manifest --write [--include-site]
    python3 -m tools.offline_manifest --check [--include-site]
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys
from typing import Any

from challenges.registry.validator import (
    DEFAULT_SCHEMAS_DIR,
    ValidationError,
    load_json_strict,
    validate_against_schema,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_SITE_ROOT = REPO_ROOT.parent / "race-to-zero.github.io"
DEFAULT_MANIFEST_PATH = REPO_ROOT / "supply_chain" / "offline_manifest.json"
DEFAULT_SCHEMA_PATH = DEFAULT_SCHEMAS_DIR / "offline-dependency-manifest.schema.json"

LEAN_4_14_0_URL = (
    "https://github.com/leanprover/lean4/releases/download/v4.14.0/lean-4.14.0-linux.tar.zst"
)
LEAN_4_14_0_SHA256 = "320f18e7d58271d95fced740522b5a5ed41b85b2af5bf0e8ab9a8dbc380e450a"

LEAN_4_36_0_URL = (
    "https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst"
)
LEAN_4_36_0_SHA256 = "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb"
LEAN_4_36_0_ZIP_SHA256 = "92a996be487b48e1c2f2985be6b150490475c94d02f5a5e26665a9dab780902a"
LEAN_4_36_0_DIGEST_SOURCE = "https://api.github.com/repos/leanprover/lean4/releases/tags/v4.36.0"

BEAN_0_5_3_WHEEL_URL = (
    "https://files.pythonhosted.org/packages/f2/8c/"
    "0cd0d3bd894863529c9a611c8797bb808e90b1666e9f34865df5660065a8/"
    "bean_lang-0.5.3-py3-none-any.whl"
)
BEAN_0_5_3_WHEEL_SHA256 = "35af6e5036eb583db641b535cf015990f966302625bced841270d0db433f3e87"
BEAN_0_5_3_SDIST_SHA256 = "12b27cad45169c570dc873b6afe121890e3907831c4e57927b31cafb64ffd367"
BEAN_0_5_3_DIGEST_SOURCE = "https://pypi.org/pypi/bean-lang/0.5.3/json"
BEAN_0_5_3_RECORD_SHA256 = "6d2eda0cc89f3a417ac39cce03edf9d596f576e2a99e772a13ad789d2601261e"
BEAN_0_5_3_METADATA_SHA256 = "6739b3a42e1516739285e9c3354a3f17fee3f6d871bd48d9e6ead89ded9aabb3"

_LOCAL_ARTIFACT_SPECS: tuple[tuple[str, str], ...] = (
    ("checkers/lean/lean-toolchain", "Pinned Lean 4.14.0 toolchain selector"),
    ("checkers/lean/lake-manifest.json", "Lean Lake manifest (zero external packages)"),
    ("checkers/lean/check_axioms.py", "Independent Lean theorem & axiom checker"),
    ("checkers/bean/upstream_pins.json", "Pinned Bean/CuBeans upstream metadata"),
    ("checkers/bean/sbean.py", "Positive AST allowlist & resource analyzer for .sbean"),
    ("security/sandbox.py", "Disposable bwrap + cgroups v2 CPU isolation sandbox"),
    ("tools/sbom.py", "Offline CycloneDX SBOM & 40-char workflow pin checker"),
    ("pyproject.toml", "Python package metadata (zero mandatory runtime dependencies)"),
)

_SITE_ARTIFACT_SPECS: tuple[tuple[str, str], ...] = (
    ("package.json", "Website direct dependency declarations"),
    ("package-lock.json", "Website npm lockfile (content-addressed integrity)"),
    ("public/fonts/SpaceGrotesk_700Bold.ttf", "Bundled Space Grotesk Bold font"),
    ("public/fonts/OFL-SpaceGrotesk.txt", "Space Grotesk SIL OFL 1.1 licence text"),
    ("public/fonts/roboto/Roboto_400Regular.ttf", "Bundled Roboto Regular font"),
    ("public/fonts/roboto/Roboto_700Bold.ttf", "Bundled Roboto Bold font"),
    ("public/fonts/roboto/OFL.txt", "Roboto SIL OFL 1.1 licence text"),
)

_NOTICE_SPECS: tuple[tuple[str, str, str], ...] = (
    ("open-algorithm-agents", "LICENSE", "Apache License 2.0 (original Race to Zero code)"),
    ("open-algorithm-agents", "NOTICE", "Optional Apache NOTICE file (not present in repo)"),
    ("open-algorithm-agents", "THIRD_PARTY_NOTICES.md", "Third-party notices and licence inventory"),
    ("race-to-zero.github.io", "public/fonts/OFL-SpaceGrotesk.txt", "SIL OFL 1.1 for Space Grotesk Bold"),
    ("race-to-zero.github.io", "public/fonts/roboto/OFL.txt", "SIL OFL 1.1 for Roboto Regular/Bold"),
)


def _sha256_file(path: Path) -> tuple[str, int]:
    raw = path.read_bytes()
    return hashlib.sha256(raw).hexdigest(), len(raw)


def _is_archive_cached_locally(filename_glob: str) -> bool:
    for root in (Path.home() / ".cache", Path("/opt")):
        if not root.is_dir():
            continue
        for candidate in root.glob(f"**/{filename_glob}"):
            if candidate.is_file():
                return True
    return False


def _find_installed_bean_dist_info() -> dict[str, Any] | None:
    """Inspect optional installed bean_lang-0.5.3.dist-info without mutating env."""
    candidates = [
        Path.home() / "miniconda3/envs/racetozero/lib/python3.14/site-packages/bean_lang-0.5.3.dist-info",
    ]
    for d in candidates:
        rec = d / "RECORD"
        meta = d / "METADATA"
        if rec.is_file() and meta.is_file():
            meta_text = meta.read_text(encoding="utf-8")
            req_lines = [ln for ln in meta_text.splitlines() if ln.lower().startswith("requires-dist:")]
            mandatory = [ln for ln in req_lines if "extra ==" not in ln.lower()]
            return {
                "record_sha256": _sha256_file(rec)[0],
                "metadata_sha256": _sha256_file(meta)[0],
                "mandatory_requires_dist": len(mandatory),
                "optional_extra_requires_dist": len(req_lines) - len(mandatory),
            }
    return None


def build_offline_manifest(
    *,
    repo_root: Path = REPO_ROOT,
    site_root: Path = DEFAULT_SITE_ROOT,
    generated_date: str = "2026-12-28",
) -> dict[str, Any]:
    pins = load_json_strict(repo_root / "checkers" / "bean" / "upstream_pins.json")
    bean_pin = pins["bean"]
    cubeans_pin = pins["cubeans"]

    local_artifacts: list[dict[str, Any]] = []
    for rel, role in _LOCAL_ARTIFACT_SPECS:
        fp = repo_root / rel
        if not fp.is_file():
            raise FileNotFoundError(f"Required local artifact missing: {fp}")
        digest, size = _sha256_file(fp)
        local_artifacts.append(
            {
                "path": rel,
                "sha256": digest,
                "bytes": size,
                "role": role,
                "required": True,
            }
        )

    site_artifacts: list[dict[str, Any]] = []
    if site_root.is_dir():
        for rel, role in _SITE_ARTIFACT_SPECS:
            fp = site_root / rel
            if fp.is_file():
                digest, size = _sha256_file(fp)
                site_artifacts.append(
                    {
                        "path": rel,
                        "sha256": digest,
                        "bytes": size,
                        "role": role,
                        "required": True,
                    }
                )

    notice_files: list[dict[str, Any]] = []
    for repo_name, rel, scope in _NOTICE_SPECS:
        base = repo_root if repo_name == "open-algorithm-agents" else site_root
        fp = base / rel
        if fp.is_file():
            digest, size = _sha256_file(fp)
            notice_files.append(
                {
                    "repo": repo_name,
                    "path": rel,
                    "present": True,
                    "sha256": digest,
                    "bytes": size,
                    "licence_scope": scope,
                }
            )
        else:
            notice_files.append(
                {
                    "repo": repo_name,
                    "path": rel,
                    "present": False,
                    "sha256": None,
                    "bytes": None,
                    "licence_scope": scope,
                }
            )

    lean14_cached = _is_archive_cached_locally("lean-4.14.0-linux.tar.zst")
    lean36_cached = _is_archive_cached_locally("lean-4.36.0-linux.tar.zst")
    bean_whl_cached = _is_archive_cached_locally("bean_lang-0.5.3*.whl")
    dist_info = _find_installed_bean_dist_info()
    if dist_info is not None:
        dist_note = (
            f"dist-info RECORD={dist_info['record_sha256']} "
            f"METADATA={dist_info['metadata_sha256']} "
            f"(mandatory_deps={dist_info['mandatory_requires_dist']}, "
            f"optional_extras={dist_info['optional_extra_requires_dist']})"
        )
    else:
        dist_note = (
            f"dist-info pinned RECORD={BEAN_0_5_3_RECORD_SHA256} "
            f"METADATA={BEAN_0_5_3_METADATA_SHA256} "
            "(mandatory_deps=0, optional_extras=10)"
        )

    toolchains: list[dict[str, Any]] = [
        {
            "name": "lean",
            "version": "4.14.0",
            "licence": "Apache-2.0",
            "install_status": "installed_and_ci_tarball_pinned",
            "mirror_status": "unprovisioned",
            "artifact_url": LEAN_4_14_0_URL,
            "archive_or_wheel_sha256": LEAN_4_14_0_SHA256,
            "commit_sha": None,
            "dependencies": [],
            "notes": (
                f"Official tarball SHA-256 verified live (cold lake build + 62 theorems). "
                f"local_archive_cached={str(lean14_cached).lower()}; mirror unprovisioned."
            ),
        },
        {
            "name": "lean-companion-bean-strict-v1",
            "version": "4.36.0",
            "licence": "Apache-2.0",
            "install_status": "companion_pinned_not_migrated",
            "mirror_status": "unprovisioned",
            "artifact_url": LEAN_4_36_0_URL,
            "archive_or_wheel_sha256": LEAN_4_36_0_SHA256,
            "commit_sha": None,
            "dependencies": [],
            "notes": (
                f"digest_source={LEAN_4_36_0_DIGEST_SOURCE} (published 2026-11-16; "
                f"tar.zst=607649028 B; zip_sha256={LEAN_4_36_0_ZIP_SHA256}). "
                f"local_archive_cached={str(lean36_cached).lower()}; mirror unprovisioned. "
                "Drop-in upgrade fails (13 errors in 4/6 modules); kept companion only."
            ),
        },
        {
            "name": "bean-lang",
            "version": str(bean_pin["pypi_version"]),
            "licence": str(bean_pin["license"]),
            "install_status": "optional_installed_in_conda_racetozero",
            "mirror_status": "unprovisioned",
            "artifact_url": BEAN_0_5_3_WHEEL_URL,
            "archive_or_wheel_sha256": BEAN_0_5_3_WHEEL_SHA256,
            "commit_sha": str(bean_pin["commit"]),
            "dependencies": list(bean_pin.get("pypi_dependencies", [])),
            "notes": (
                f"digest_source={BEAN_0_5_3_DIGEST_SOURCE}; "
                f"sdist_sha256={BEAN_0_5_3_SDIST_SHA256}; "
                f"local_archive_cached={str(bean_whl_cached).lower()}; {dist_note}."
            ),
        },
        {
            "name": "cubeans",
            "version": str(cubeans_pin["pypi_version"]),
            "licence": str(cubeans_pin["license"]),
            "install_status": str(cubeans_pin["install_status"]),
            "mirror_status": "unprovisioned",
            "artifact_url": str(cubeans_pin["url"]),
            "archive_or_wheel_sha256": None,
            "commit_sha": str(cubeans_pin["commit"]),
            "dependencies": [],
            "notes": (
                "Reported MIT in upstream_pins.json (direct LICENSE inspection required at "
                "pinned checkout); local_archive_cached=false; not_installed_cpu_only."
            ),
        },
    ]

    return {
        "schema_version": "rtz-offline-dependency-manifest-v1",
        "generated_date": generated_date,
        "verification_policy": "fail_closed_on_missing_or_mismatched_digest",
        "offline_reproducibility_claim": (
            "tested_partial_lean_4_14_0_and_stdlib_only_no_indefinite_claim"
        ),
        "mirrors": [],
        "mirror_status_note": (
            "planned_unprovisioned_outside_founder_namespace — no external immutable artifact "
            "mirror is provisioned yet."
        ),
        "toolchains": toolchains,
        "local_artifacts": local_artifacts,
        "site_artifacts": site_artifacts,
        "licence_notice_files": notice_files,
    }


def verify_offline_manifest(
    manifest: dict[str, Any] | None = None,
    *,
    manifest_path: Path = DEFAULT_MANIFEST_PATH,
    repo_root: Path = REPO_ROOT,
    site_root: Path = DEFAULT_SITE_ROOT,
    include_site: bool = True,
) -> dict[str, Any]:
    """Fail-closed verifier checking schema compliance and every on-disk SHA-256 digest."""
    doc = load_json_strict(manifest_path) if manifest is None else manifest
    schema = load_json_strict(DEFAULT_SCHEMA_PATH)
    validate_against_schema(doc, schema)

    errors: list[str] = []
    checked_local = 0
    checked_site = 0
    checked_notices = 0

    for item in doc["local_artifacts"]:
        fp = repo_root / item["path"]
        if not fp.is_file():
            if item["required"]:
                errors.append(f"Missing required local artifact: {item['path']}")
            continue
        actual_sha, actual_bytes = _sha256_file(fp)
        if actual_sha != item["sha256"] or actual_bytes != item["bytes"]:
            errors.append(
                f"Digest mismatch for local artifact {item['path']}: "
                f"expected={item['sha256']} ({item['bytes']} B), "
                f"actual={actual_sha} ({actual_bytes} B)"
            )
        checked_local += 1

    if include_site and site_root.is_dir():
        for item in doc["site_artifacts"]:
            fp = site_root / item["path"]
            if not fp.is_file():
                if item["required"]:
                    errors.append(f"Missing required site artifact: {item['path']}")
                continue
            actual_sha, actual_bytes = _sha256_file(fp)
            if actual_sha != item["sha256"] or actual_bytes != item["bytes"]:
                errors.append(
                    f"Digest mismatch for site artifact {item['path']}: "
                    f"expected={item['sha256']} ({item['bytes']} B), "
                    f"actual={actual_sha} ({actual_bytes} B)"
                )
            checked_site += 1

    for nf in doc["licence_notice_files"]:
        if nf["repo"] == "race-to-zero.github.io" and (not include_site or not site_root.is_dir()):
            continue
        base = repo_root if nf["repo"] == "open-algorithm-agents" else site_root
        fp = base / nf["path"]
        if nf["present"]:
            if not fp.is_file():
                errors.append(f"Declared present notice file missing: {nf['repo']}:{nf['path']}")
                continue
            actual_sha, actual_bytes = _sha256_file(fp)
            if actual_sha != nf["sha256"] or actual_bytes != nf["bytes"]:
                errors.append(
                    f"Digest mismatch for notice file {nf['repo']}:{nf['path']}"
                )
            checked_notices += 1
        elif fp.is_file():
            errors.append(
                f"Notice file {nf['repo']}:{nf['path']} now exists on disk; regenerate manifest"
            )

    # Verify installed optional bean-lang dist-info digests when present in host conda env
    dist_info = _find_installed_bean_dist_info()
    if dist_info is not None:
        if dist_info["record_sha256"] != BEAN_0_5_3_RECORD_SHA256:
            errors.append(
                f"Installed bean-lang RECORD SHA-256 drift: "
                f"expected={BEAN_0_5_3_RECORD_SHA256}, actual={dist_info['record_sha256']}"
            )
        if dist_info["metadata_sha256"] != BEAN_0_5_3_METADATA_SHA256:
            errors.append(
                f"Installed bean-lang METADATA SHA-256 drift: "
                f"expected={BEAN_0_5_3_METADATA_SHA256}, actual={dist_info['metadata_sha256']}"
            )
        if dist_info["mandatory_requires_dist"] != 0:
            errors.append(
                f"Unexpected mandatory Requires-Dist entries in bean-lang 0.5.3: "
                f"{dist_info['mandatory_requires_dist']}"
            )

    if errors:
        raise ValidationError("; ".join(errors))

    return {
        "checked_local": checked_local,
        "checked_site": checked_site,
        "checked_notices": checked_notices,
        "toolchains": len(doc["toolchains"]),
        "mirrors": len(doc["mirrors"]),
        "bean_dist_info_verified": dist_info is not None,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Generate or verify Race to Zero offline dependency manifest."
    )
    parser.add_argument("--manifest", type=Path, default=DEFAULT_MANIFEST_PATH)
    parser.add_argument("--write", action="store_true", help="Write fresh manifest to --manifest")
    parser.add_argument("--check", action="store_true", help="Verify local digests fail-closed")
    parser.add_argument("--include-site", action="store_true", default=False)
    parser.add_argument("--no-include-site", action="store_true", default=False)
    args = parser.parse_args(argv)

    include_site = (not args.no_include_site) and (args.include_site or DEFAULT_SITE_ROOT.is_dir())

    if args.write:
        doc = build_offline_manifest()
        args.manifest.parent.mkdir(parents=True, exist_ok=True)
        args.manifest.write_text(json.dumps(doc, indent=2) + "\n", encoding="utf-8")
        print(
            f"WROTE {args.manifest} "
            f"(toolchains={len(doc['toolchains'])}, local={len(doc['local_artifacts'])}, "
            f"site={len(doc['site_artifacts'])}, notices={len(doc['licence_notice_files'])})"
        )
        if not args.check:
            return 0

    try:
        res = verify_offline_manifest(
            manifest_path=args.manifest,
            include_site=include_site,
        )
        print(
            "OFFLINE MANIFEST CHECK PASS: "
            f"local={res['checked_local']}, site={res['checked_site']}, "
            f"notices={res['checked_notices']}, toolchains={res['toolchains']}, "
            f"mirrors={res['mirrors']}"
        )
        return 0
    except ValidationError as exc:
        print(f"OFFLINE MANIFEST CHECK FAIL: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
