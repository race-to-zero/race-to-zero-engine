# SPDX-License-Identifier: Apache-2.0
"""Optimizer-agnostic interface, reference library, and Safe `.sbean` v2 (`#@kind opt`) profile."""

from __future__ import annotations

import importlib
from typing import Any

_EXPORTS: dict[str, str] = {
    # optimisers.interface
    "SUPPORTED_SPACE_TYPES": "interface",
    "BudgetTracker": "interface",
    "EvaluationFeedback": "interface",
    "EvaluationRequest": "interface",
    "Optimiser": "interface",
    "OptimiserCapabilities": "interface",
    "OptimiserState": "interface",
    "SearchSpace": "interface",
    # optimisers.library
    "OPTIMISER_REGISTRY": "library",
    "CMAESOptimiser": "library",
    "CoordinateSearchOptimiser": "library",
    "CrossEntropyMethodOptimiser": "library",
    "DifferentialEvolutionOptimiser": "library",
    "EvolutionStrategyOptimiser": "library",
    "GeneticAlgorithmOptimiser": "library",
    "HillClimbingOptimiser": "library",
    "LocalSearchOptimiser": "library",
    "MAPElitesOptimiser": "library",
    "MetropolisOptimiser": "library",
    "PTEMCProbeAdapter": "library",
    "ParallelTemperingOptimiser": "library",
    "ParticleSwarmOptimiser": "library",
    "RandomRestartOptimiser": "library",
    "SimulatedAnnealingOptimiser": "library",
    "SurrogateAssistedOptimiser": "library",
    "UniformRandomOptimiser": "library",
    "get_optimiser": "library",
    "list_optimisers": "library",
    # optimisers.obean (canonical `.sbean` v2 #@kind opt + legacy migration)
    "BUILTIN_OBEAN_PROGRAMS": "obean",
    "BUILTIN_SBEAN_OPT_PROGRAMS": "obean",
    "ObeanError": "obean",
    "ObeanOptimiser": "obean",
    "ObeanProgram": "obean",
    "ObeanValidationResult": "obean",
    "SbeanOptimiser": "obean",
    "migrate_obean_to_sbean_opt": "obean",
    "mutate_obean_program": "obean",
    "mutate_sbean_opt": "obean",
    "parse_obean": "obean",
    "parse_optimiser_source": "obean",
    "validate_obean": "obean",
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
