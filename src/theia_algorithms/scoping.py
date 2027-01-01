"""Strict 4-Level Hardware Claim Scoping Contract for `theia-algorithms`.

Separates:
  Level 1: `level_1_idealized_mathematical_model` (proved identities under idealized `G_off = 0`)
  Level 2: `level_2_executable_simulation` (exact `Fraction` / `float32` software simulation)
  Level 3: `level_3_circuit_behavioral_rtl_verification` (fixed-point / netlist behavioral parity)
  Level 4: `level_4_physical_bench_measurement` (NONE CLAIMED; `physical_bench_measured = False`)
"""
from __future__ import annotations

from collections.abc import Sequence
from typing import Any

from .admission import algo_check

LEVEL_1_IDEALIZED_MATH: str = "level_1_idealized_mathematical_model"
LEVEL_2_EXECUTABLE_SIM: str = "level_2_executable_simulation"
LEVEL_3_BEHAVIORAL_RTL: str = "level_3_circuit_behavioral_rtl_verification"
LEVEL_4_PHYSICAL_BENCH: str = "level_4_physical_bench_measurement"

ALLOWED_CLAIMED_LEVELS: frozenset[str] = frozenset({
    LEVEL_1_IDEALIZED_MATH,
    LEVEL_2_EXECUTABLE_SIM,
    LEVEL_3_BEHAVIORAL_RTL,
})

HARDWARE_CLAIM_LEVELS: tuple[dict[str, Any], ...] = (
    {
        "level": 1,
        "id": LEVEL_1_IDEALIZED_MATH,
        "claimed": True,
        "summary": "Proved exact algebraic and passive two-rail Kirchhoff divider identities under idealized zero off-conductance (G_off = 0, u = 0).",
    },
    {
        "level": 2,
        "id": LEVEL_2_EXECUTABLE_SIM,
        "claimed": True,
        "summary": "Exact rational (Fraction) and deterministic float32 hypergraph simulation verified against independent exact Python reference oracles.",
    },
    {
        "level": 3,
        "id": LEVEL_3_BEHAVIORAL_RTL,
        "claimed": True,
        "summary": "Bit-exact fixed-point and behavioral netlist/RTL parity checks without physical tape-out claims.",
    },
    {
        "level": 4,
        "id": LEVEL_4_PHYSICAL_BENCH,
        "claimed": False,
        "summary": "No fabricated silicon, physical cryogenic dilution refrigerator watts, CMOS subthreshold leakage, or bench power measurements are claimed.",
    },
)

ZERO_POWER_MODEL_PRECONDITIONS: tuple[str, ...] = (
    "idealized_zero_off_conductance_G_off_eq_0",
    "quiescent_clean_input_G_pos_eq_0",
    "passive_two_rail_nonnegative_conductances_only",
    "excludes_physical_cryo_cooler_and_cmos_subthreshold_leakage",
)


def build_hardware_claim_scope(
    level: str,
    *,
    quiescent_zero_power_reported: bool = False,
    model_assumptions: Sequence[str] = (),
) -> dict[str, Any]:
    """Build a fail-closed 4-level hardware scoping descriptor (always refuses Level 4 bench claims)."""
    algo_check(
        level != LEVEL_4_PHYSICAL_BENCH,
        "SCOPE-LEVEL4-FORBIDDEN",
        "Level 4 physical bench measurement is explicitly unclaimed by theia-algorithms",
    )
    algo_check(
        level in ALLOWED_CLAIMED_LEVELS,
        "SCOPE-LEVEL-INVALID",
        f"Unknown hardware claim level {level!r}",
    )
    out: dict[str, Any] = {
        "level": level,
        "physical_bench_measured": False,
        "physical_bench_claim": "none_claimed",
        "cmos_subthreshold_or_cryo_cooler_zero_claimed": False,
        "model_assumptions": [str(a) for a in model_assumptions],
    }
    if quiescent_zero_power_reported:
        out["zero_power_scope_level"] = LEVEL_1_IDEALIZED_MATH
        out["zero_power_preconditions"] = list(ZERO_POWER_MODEL_PRECONDITIONS)
        out["zero_power_disclaimer"] = (
            "Idealized Level-1 passive circuit identity (G_off = 0, G_pos = 0); "
            "not a physical bench, CMOS leakage, or cryo-cooler wattage measurement."
        )
    return out


__all__ = [
    "LEVEL_1_IDEALIZED_MATH",
    "LEVEL_2_EXECUTABLE_SIM",
    "LEVEL_3_BEHAVIORAL_RTL",
    "LEVEL_4_PHYSICAL_BENCH",
    "ALLOWED_CLAIMED_LEVELS",
    "HARDWARE_CLAIM_LEVELS",
    "ZERO_POWER_MODEL_PRECONDITIONS",
    "build_hardware_claim_scope",
]
