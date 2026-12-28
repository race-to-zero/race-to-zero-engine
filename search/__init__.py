# SPDX-License-Identifier: Apache-2.0
"""CPU-evaluable search framework and exhaustive N03 verifier for Race to Zero."""

from __future__ import annotations

import importlib
from typing import Any

_EXPORTS: dict[str, str] = {
    # search.engines
    "DEFAULT_SHORTLIST_CAP": "engines",
    "CuBeansPTEMCAdapter": "engines",
    "EvaluationResult": "engines",
    "LocalSearch": "engines",
    "MapElitesSearch": "engines",
    "Proposal": "engines",
    "RandomSearch": "engines",
    "SearchEngine": "engines",
    "SearchMode": "engines",
    "SearchResult": "engines",
    "SearchTask": "engines",
    "ShortlistedCandidate": "engines",
    "make_m01_schedule_task": "engines",
    "make_n03_task": "engines",
    "probe_cubeans_availability": "engines",
    # search.experiment
    "DEFAULT_MAX_PROPOSALS": "experiment",
    "DEFAULT_MAX_SECONDS": "experiment",
    "DEFAULT_SEEDS": "experiment",
    "run_experiment": "experiment",
    # search.n03_exhaustive
    "DEFAULT_REGISTRY_PATH": "n03_exhaustive",
    "EXPECTED_FIRST_OPTIMAL": "n03_exhaustive",
    "EXPECTED_OPTIMAL_COST": "n03_exhaustive",
    "EXPECTED_STAIRCASE": "n03_exhaustive",
    "EXPECTED_TIED_OPTIMAL_COUNT": "n03_exhaustive",
    "EXPECTED_TOTAL_PERMUTATIONS": "n03_exhaustive",
    "enumerate_n03": "n03_exhaustive",
    "evaluate_n03_permutation": "n03_exhaustive",
    "load_n03_spec": "n03_exhaustive",
}

__all__ = sorted(_EXPORTS.keys())


def __getattr__(name: str) -> Any:
    submodule = _EXPORTS.get(name)
    if submodule is None:
        raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
    mod = importlib.import_module(f".{submodule}", __name__)
    value = getattr(mod, name)
    globals()[name] = value
    return value
