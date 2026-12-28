# SPDX-License-Identifier: Apache-2.0
"""Genuine optional version-checked adapter for upstream CuBeans PT-EMC.

Keeps Race to Zero cleanly separated from CuBeans (zero vendoring of CuBeans):
- Verifies exact pinned commit ``99bbba880dfc271e740c230f0dfe268a6eadc125``.
- Separates ``pt_emc_algorithmic_available`` (pure-Python ``EvolutionSpace`` +
  ``PTEMCSurrogateOptimizer`` + ``scikit-learn`` ExtraTrees surrogate) from
  ``bean_kernel_evo_available`` (requires matched ``beanc`` 0.5.3, ``lean`` 4.36.0,
  and ``nvcc``).
- Fails closed transparently when CuBeans, exact commit pin, or ``scikit-learn``
  is absent (returns ``pt_emc_available=False`` with explicit reason).
- Records exact upstream API notes, including the divergence between
  ``resolve_optimizer(None)`` (returns ``PTEMCSurrogateOptimizer``) and
  ``make_schema_proposer(..., optimizer=None)`` (returns ``SurrogateMAPElites``).
"""

from __future__ import annotations

import importlib
import importlib.metadata
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import time
from typing import Any, Callable, Sequence

from checkers.bean.adapter import load_upstream_pins, probe_host_toolchain

from .spaces import AlgorithmicSearchSpace, SpaceEvaluation

PINNED_CUBEANS_COMMIT = "99bbba880dfc271e740c230f0dfe268a6eadc125"

CUBEANS_API_NOTES: dict[str, str] = {
    "pinned_commit": PINNED_CUBEANS_COMMIT,
    "resolve_optimizer_none": (
        "cubeans.evolve.optimizers.resolve_optimizer(None) returns PTEMCSurrogateOptimizer()."
    ),
    "make_schema_proposer_none_divergence": (
        "DIVERGENCE: cubeans.evolve.optimizers.make_schema_proposer(schema, optimizer=None) "
        "bypasses resolve_optimizer(None) and directly instantiates SurrogateMAPElites "
        "(2D EHVI + 1-knob neighbors) instead of wrapping PTEMCSurrogateOptimizer via "
        "SchemaOptimizerAdapter. Always pass optimizer='pt_emc' explicitly if PT-EMC is desired."
    ),
    "native_cpp_dispatch_flag": (
        "cubeans/runtime/native.py hardcodes '-std=c++17', which fails against PyTorch 2.16+ "
        "headers requiring C++20 (#error C++20 or later compatible compiler is required to use "
        "PyTorch); CuBeans warns and falls back to Python custom_op. CXXFLAGS does not override "
        "the hardcoded flag in native.py."
    ),
    "evolution_space_signature": (
        "EvolutionSpace(seeds, fingerprint_fn, mutate_fn, crossover_fn=None, "
        "schedule_mutate_fn=None, mechanism_fn=None, features_fn=None, "
        "continuous_get_fn=None, continuous_set_fn=None)"
    ),
    "candidate_outcome_signature": (
        "CandidateOutcome(fingerprint, fitness, error, cosine=1.0, feasible=True, "
        "trainable=False, mechanism='default', failed=False, fidelity='full', payload=None)"
    ),
    "pt_emc_methods": (
        "bind(space, *, seed=20261223) -> EvolutionaryOptimizer; "
        "ask() -> Optional[Tuple[Any, str]]; "
        "ask_batch(batch_size=4) -> List[Tuple[Any, str]]; "
        "tell(candidate, outcome) -> None; "
        "stats() -> Dict[str, Any]"
    ),
}


def _detect_editable_cubeans_root() -> Path | None:
    """Resolve editable install root from PEP 610 direct_url.json if present."""
    try:
        dist = importlib.metadata.distribution("cubeans")
    except importlib.metadata.PackageNotFoundError:
        return None
    raw_url = dist.read_text("direct_url.json")
    if not raw_url:
        return None
    try:
        info = json.loads(raw_url)
    except json.JSONDecodeError:
        return None
    url = str(info.get("url", ""))
    if url.startswith("file://"):
        candidate = Path(url[len("file://") :])
        if candidate.is_dir():
            return candidate
    return None


def _git_head(repo_root: Path) -> str | None:
    try:
        proc = subprocess.run(
            ["git", "-C", str(repo_root), "rev-parse", "HEAD"],
            capture_output=True,
            text=True,
            timeout=5.0,
            check=False,
            shell=False,
        )
        return proc.stdout.strip() if proc.returncode == 0 else None
    except (OSError, subprocess.SubprocessError):
        return None


def _import_cubeans_optimizers_quietly() -> Any:
    """Import ``cubeans.evolve.optimizers`` while skipping failing C++ op build.

    Does NOT swallow genuine ImportError/RuntimeError from optimizer modules.
    Restores ``os.environ`` cleanly after import.
    """
    sentinel = object()
    prev = os.environ.get("CUBEANS_DISABLE_CPP_DISPATCH", sentinel)
    if prev is sentinel:
        os.environ["CUBEANS_DISABLE_CPP_DISPATCH"] = "1"
    try:
        return importlib.import_module("cubeans.evolve.optimizers")
    finally:
        if prev is sentinel:
            os.environ.pop("CUBEANS_DISABLE_CPP_DISPATCH", None)


def _probe_bean_version() -> str | None:
    try:
        return importlib.metadata.version("bean-lang")
    except importlib.metadata.PackageNotFoundError:
        return None


def _probe_cubeans_version() -> str | None:
    try:
        return importlib.metadata.version("cubeans")
    except importlib.metadata.PackageNotFoundError:
        return None


def probe_cubeans_runtime(
    *,
    cubeans_root: Path | None = None,
    pins_path: Path | None = None,
) -> dict[str, Any]:
    """Probe real pinned CuBeans availability, separating algorithmic vs kernel evolution.

    Returns exact keys consumed by ``search.engines.probe_cubeans_availability``,
    ``optimisers/library.py``, and ``search/expressiveness_bench.py``:
      - ``pt_emc_available`` (bool): True iff pinned CuBeans algorithmic PT-EMC
        (``EvolutionSpace`` + ``PTEMCSurrogateOptimizer`` + ``scikit-learn``) is usable.
      - ``pt_emc_algorithmic_available`` (bool): identical to ``pt_emc_available``.
      - ``bean_kernel_evo_available`` (bool): True iff algorithmic PT-EMC is available AND
        ``beanc``/``lean`` match upstream pins AND ``nvcc`` is present on PATH.
      - ``strict_v1_available`` (bool): True iff ``beanc``/``lean`` match pin and
        ``BEAN_LEAN_DIR`` is configured.
      - ``pinned_cubeans_commit``, ``observed_commit``, ``fallback_reason``, ``kernel_evo_reason``.
    """
    pins = load_upstream_pins(pins_path)
    pinned_commit = str(pins["cubeans"]["commit"])
    pinned_bean_ver = str(pins["bean"]["pypi_version"])
    pinned_lean_ver = str(pins["bean"]["required_lean_version"])
    toolchain = probe_host_toolchain(pins_path=pins_path)
    observed_bean_ver = _probe_bean_version()
    observed_cubeans_ver = _probe_cubeans_version()
    nvcc_path = shutil.which("nvcc") or (
        "/usr/local/cuda/bin/nvcc" if Path("/usr/local/cuda/bin/nvcc").is_file() else None
    )

    env_root = os.environ.get("CUBEANS_ROOT")
    explicit_root = cubeans_root if cubeans_root is not None else (Path(env_root) if env_root else None)
    spec_found = importlib.util.find_spec("cubeans") is not None

    base_meta: dict[str, Any] = {
        "pinned_cubeans_commit": pinned_commit,
        "observed_commit": None,
        "cubeans_version": observed_cubeans_ver,
        "sklearn_available": False,
        "pinned_bean_version": pinned_bean_ver,
        "observed_bean_version": observed_bean_ver,
        "pinned_lean_version": pinned_lean_ver,
        "observed_lean_version": toolchain.get("lean_version"),
        "nvcc_available": bool(nvcc_path),
        "nvcc_path": nvcc_path,
        "pt_emc_available": False,
        "pt_emc_algorithmic_available": False,
        "bean_kernel_evo_available": False,
        "strict_v1_available": False,
        "fallback_reason": None,
        "kernel_evo_reason": None,
    }

    if explicit_root is None and not spec_found:
        base_meta["fallback_reason"] = (
            f"CuBeans (pinned commit {pinned_commit[:12]}) is not installed on host "
            "and CUBEANS_ROOT is not set; using transparent cpu_local_fallback."
        )
        base_meta["kernel_evo_reason"] = base_meta["fallback_reason"]
        return base_meta

    resolved_root = explicit_root if explicit_root is not None else _detect_editable_cubeans_root()
    if resolved_root is None:
        base_meta["fallback_reason"] = (
            "CuBeans package is present without an explicit git root or editable direct_url.json; "
            f"cannot verify pinned commit {pinned_commit[:12]}. Using transparent cpu_local_fallback."
        )
        base_meta["kernel_evo_reason"] = base_meta["fallback_reason"]
        return base_meta

    if not resolved_root.is_dir():
        base_meta["fallback_reason"] = (
            f"Configured CuBeans root {resolved_root} does not exist; "
            "using transparent cpu_local_fallback."
        )
        base_meta["kernel_evo_reason"] = base_meta["fallback_reason"]
        return base_meta

    observed = _git_head(resolved_root)
    base_meta["observed_commit"] = observed
    if observed != pinned_commit:
        base_meta["fallback_reason"] = (
            f"CuBeans revision mismatch (observed={observed!r}, "
            f"expected={pinned_commit}); using transparent cpu_local_fallback."
        )
        base_meta["kernel_evo_reason"] = base_meta["fallback_reason"]
        return base_meta

    if not spec_found:
        base_meta["fallback_reason"] = (
            f"CuBeans checkout at {resolved_root} matches pinned commit {pinned_commit[:12]}, "
            "but package 'cubeans' is not importable in this Python environment; "
            "using transparent cpu_local_fallback."
        )
        base_meta["kernel_evo_reason"] = base_meta["fallback_reason"]
        return base_meta

    try:
        opt_mod = _import_cubeans_optimizers_quietly()
    except Exception as exc:
        base_meta["fallback_reason"] = (
            f"Failed to import cubeans.evolve.optimizers ({type(exc).__name__}: {exc}); "
            "using transparent cpu_local_fallback."
        )
        base_meta["kernel_evo_reason"] = base_meta["fallback_reason"]
        return base_meta

    required_attrs = (
        "EvolutionSpace",
        "CandidateOutcome",
        "PTEMCSurrogateOptimizer",
        "resolve_optimizer",
    )
    missing = [a for a in required_attrs if not hasattr(opt_mod, a)]
    if missing:
        base_meta["fallback_reason"] = (
            f"cubeans.evolve.optimizers missing required symbols {missing}; "
            "using transparent cpu_local_fallback."
        )
        base_meta["kernel_evo_reason"] = base_meta["fallback_reason"]
        return base_meta

    has_sklearn = bool(getattr(opt_mod, "HAS_SKLEARN", False))
    base_meta["sklearn_available"] = has_sklearn
    if not has_sklearn:
        base_meta["fallback_reason"] = (
            "scikit-learn is unavailable so PTEMCSurrogateOptimizer ExtraTrees surrogate "
            "is inactive; using transparent cpu_local_fallback."
        )
        base_meta["kernel_evo_reason"] = base_meta["fallback_reason"]
        return base_meta

    # Algorithmic PT-EMC is genuinely available and revision-matched!
    base_meta["pt_emc_available"] = True
    base_meta["pt_emc_algorithmic_available"] = True
    base_meta["fallback_reason"] = None

    # Separately assess Bean kernel evolution / strict_v1 readiness (NEVER overstate!).
    kernel_blockers: list[str] = []
    if observed_bean_ver != pinned_bean_ver:
        kernel_blockers.append(
            f"bean-lang version mismatch (observed={observed_bean_ver!r}, pinned={pinned_bean_ver!r})"
        )
    if toolchain.get("beanc_available") is not True:
        kernel_blockers.append("beanc CLI unavailable")
    if toolchain.get("lean_matches_pin") is not True:
        kernel_blockers.append(
            f"Lean version mismatch (observed={toolchain.get('lean_version')!r}, pinned={pinned_lean_ver!r})"
        )
    if not nvcc_path:
        kernel_blockers.append("nvcc unavailable")

    bean_lean_dir = os.environ.get("BEAN_LEAN_DIR")
    base_meta["strict_v1_available"] = (
        observed_bean_ver == pinned_bean_ver
        and toolchain.get("beanc_available") is True
        and toolchain.get("lean_matches_pin") is True
        and bool(bean_lean_dir and Path(bean_lean_dir).is_dir())
    )
    if kernel_blockers:
        base_meta["bean_kernel_evo_available"] = False
        base_meta["kernel_evo_reason"] = "; ".join(kernel_blockers)
    else:
        base_meta["bean_kernel_evo_available"] = True
        base_meta["kernel_evo_reason"] = None
    return base_meta


def load_cubeans_optimizer_symbols() -> dict[str, Any]:
    """Import and return upstream CuBeans optimizer classes/functions."""
    opt_mod = _import_cubeans_optimizers_quietly()
    return {
        "EvolutionSpace": opt_mod.EvolutionSpace,
        "CandidateOutcome": opt_mod.CandidateOutcome,
        "EvolutionaryOptimizer": opt_mod.EvolutionaryOptimizer,
        "PTEMCSurrogateOptimizer": opt_mod.PTEMCSurrogateOptimizer,
        "MAPElitesOptimizer": opt_mod.MAPElitesOptimizer,
        "SurrogateMAPElitesOptimizer": opt_mod.SurrogateMAPElitesOptimizer,
        "RandomSearchOptimizer": opt_mod.RandomSearchOptimizer,
        "resolve_optimizer": opt_mod.resolve_optimizer,
        "HAS_SKLEARN": bool(getattr(opt_mod, "HAS_SKLEARN", False)),
    }


def run_cubeans_optimizer_batched(
    space: AlgorithmicSearchSpace,
    batch_eval_fn: Callable[[list[Any]], list[SpaceEvaluation]],
    *,
    seed: int = 0,
    max_proposals: int = 128,
    batch_size: int = 16,
    max_seconds: float = 900.0,
    optimizer_name: str = "pt_emc",
    optimizer_kwargs: dict[str, Any] | None = None,
    clock: Callable[[], float] | None = None,
) -> dict[str, Any]:
    """Run upstream CuBeans ``EvolutionaryOptimizer`` using ``ask_batch`` / ``tell``.

    Always resolves ``optimizer_name`` explicitly (never calling
    ``make_schema_proposer(..., optimizer=None)``).
    Every candidate is evaluated independently by ``batch_eval_fn``.
    """
    syms = load_cubeans_optimizer_symbols()
    if optimizer_kwargs:
        if optimizer_name in ("pt_emc", "pt_emc_surrogate", "default"):
            opt = syms["PTEMCSurrogateOptimizer"](**optimizer_kwargs)
        elif optimizer_name == "map_elites":
            opt = syms["MAPElitesOptimizer"](**optimizer_kwargs)
        elif optimizer_name in ("surrogate", "surrogate_map_elites"):
            opt = syms["SurrogateMAPElitesOptimizer"](**optimizer_kwargs)
        elif optimizer_name == "random":
            opt = syms["RandomSearchOptimizer"](**optimizer_kwargs)
        else:
            opt = syms["resolve_optimizer"](optimizer_name)
    else:
        opt = syms["resolve_optimizer"](optimizer_name)

    ev_space = space.to_cubeans_space(syms["EvolutionSpace"])
    opt.bind(ev_space, seed=seed)

    outcome_cls = syms["CandidateOutcome"]
    now = clock if clock is not None else time.monotonic
    t0 = now()

    best_cost: float | None = float(space.baseline_cost)
    best_candidate: Any = space.baseline_candidate
    best_eval: SpaceEvaluation | None = None
    trajectory: list[dict[str, Any]] = []
    n_evaluated = 0
    n_valid = 0
    n_feasible = 0
    n_invalid = 0
    tags_seen: dict[str, int] = {}

    while n_evaluated < max_proposals:
        elapsed = max(0.0, now() - t0)
        if elapsed >= max_seconds:
            break
        k = min(batch_size, max_proposals - n_evaluated)
        if k <= 1:
            prop = opt.ask()
            batch_props = [prop] if prop is not None else []
        else:
            batch_props = opt.ask_batch(k)
        if not batch_props:
            break

        cands = [cand for cand, _tag in batch_props]
        evals = batch_eval_fn(cands)
        if len(evals) != len(batch_props):
            raise RuntimeError(f"batch_eval_fn returned {len(evals)} results for {len(batch_props)} candidates")

        for (cand, tag), ev in zip(batch_props, evals):
            n_evaluated += 1
            tags_seen[tag] = tags_seen.get(tag, 0) + 1
            outcome = ev.to_candidate_outcome(outcome_cls)
            opt.tell(cand, outcome)

            if ev.valid:
                n_valid += 1
            else:
                n_invalid += 1
            if ev.valid and ev.feasible and ev.work_cost is not None:
                n_feasible += 1
                if best_cost is None or float(ev.work_cost) < best_cost:
                    best_cost = float(ev.work_cost)
                    best_candidate = cand
                    best_eval = ev
                    trajectory.append(
                        {
                            "eval": n_evaluated,
                            "elapsed_s": round(max(0.0, now() - t0), 6),
                            "cost": float(ev.work_cost),
                            "tag": tag,
                        }
                    )

    total_elapsed = max(0.0, now() - t0)
    stats = opt.stats()
    return {
        "optimizer": optimizer_name,
        "upstream_class": type(opt).__name__,
        "seed": seed,
        "proposals_evaluated": n_evaluated,
        "valid_count": n_valid,
        "feasible_count": n_feasible,
        "invalid_count": n_invalid,
        "baseline_cost": float(space.baseline_cost),
        "best_cost": best_cost,
        "best_candidate": best_candidate,
        "best_eval_payload": best_eval.payload if best_eval is not None else None,
        "improved": best_cost is not None and best_cost < float(space.baseline_cost),
        "elapsed_seconds": total_elapsed,
        "trajectory": trajectory,
        "tags_seen": tags_seen,
        "optimizer_stats": stats,
    }


__all__ = [
    "CUBEANS_API_NOTES",
    "PINNED_CUBEANS_COMMIT",
    "load_cubeans_optimizer_symbols",
    "probe_cubeans_runtime",
    "run_cubeans_optimizer_batched",
]
