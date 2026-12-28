# SPDX-License-Identifier: Apache-2.0
"""Optimiser-agnostic interface, reference library, and Safe `.obean` v1 profile."""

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
    # optimisers.obean
    "BUILTIN_OBEAN_PROGRAMS": "obean",
    "ObeanError": "obean",
    "ObeanOptimiser": "obean",
    "ObeanProgram": "obean",
    "ObeanValidationResult": "obean",
    "mutate_obean_program": "obean",
    "parse_obean": "obean",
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
