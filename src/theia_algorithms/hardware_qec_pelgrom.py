"""Families 08 & 09: Cryogenic QEC (`d=3, d=5`) & Pelgrom Analog Mismatch Self-Calibration.

Strict 4-Level Hardware Claim Scoping:
  Every quiescent zero-watt (`"0"`) identity is scoped strictly to Level 1
  (`level_1_idealized_mathematical_model`: idealized passive two-rail conductance divider with
  `G_off = 0`, `G_pos = 0`). Zero physical cryo-cooler, CMOS leakage, or bench measurement
  claims are made (`physical_bench_measured = False`).
"""
from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction
from typing import Any

from .admission import (
    algo_check,
    require_exact_fraction,
    require_int_strict,
    require_pos_fraction,
)
from .scoping import LEVEL_1_IDEALIZED_MATH, LEVEL_2_EXECUTABLE_SIM, build_hardware_claim_scope
from .semantic_c14 import build_algorithms_semantic_c14_v3_receipt

THEOREM_CRYO_QEC_D3 = (
    "TheiaAlgorithms.CryoQECAndPelgrom."
    "c9c_01_toric_xor4_zero_watt_cryogenic_stabilizer_and_homological_boundary_invariance"
)
THEOREM_CRYO_QEC_D5 = (
    "TheiaAlgorithms.CryoQECAndPelgrom."
    "ta_d5_cryo_qec_clean_zero_power_vs_unfrozen_percolation_converse"
)
THEOREM_PELGROM = (
    "TheiaAlgorithms.CryoQECAndPelgrom."
    "c8c_03_ratiometric_common_mode_invariance_shunt_trim_and_msl4_weber_order"
)


def _norm_toric_qubits(items: Sequence[tuple[int, int, int]], name: str, L: int = 3) -> set[tuple[int, int, int]]:
    out: set[tuple[int, int, int]] = set()
    for idx, q in enumerate(items):
        algo_check(isinstance(q, (tuple, list)) and len(q) == 3, "QEC-QUBIT-SHAPE", f"{name}[{idx}] must be (row, col, ori)")
        r = require_int_strict(q[0], f"{name}[{idx}].row", min_val=0, max_val=L - 1)
        c = require_int_strict(q[1], f"{name}[{idx}].col", min_val=0, max_val=L - 1)
        ori = require_int_strict(q[2], f"{name}[{idx}].ori", min_val=0, max_val=1)
        key = (r, c, ori)
        if key in out:
            out.remove(key)  # Pauli X^2 = I, Z^2 = I mod 2
        else:
            out.add(key)
    return out


def toric_d3_syndrome_exact_oracle(
    x_errors: Sequence[tuple[int, int, int]] = (),
    z_errors: Sequence[tuple[int, int, int]] = (),
) -> dict[str, Any]:
    """Independent exact GF(2) `3x3` toric-code plaquette (`X`) and star (`Z`) stabilizer oracle."""
    L = 3
    xs = _norm_toric_qubits(x_errors, "x_errors", L=L)
    zs = _norm_toric_qubits(z_errors, "z_errors", L=L)

    # Plaquette (r,c) boundary: horiz (r,c,0), ((r+1)%3,c,0), vert (r,c,1), (r,(c+1)%3,1)
    plaq_defects: list[tuple[int, int]] = []
    for r in range(L):
        for c in range(L):
            bdy = ((r, c, 0), ((r + 1) % L, c, 0), (r, c, 1), (r, (c + 1) % L, 1))
            if sum(1 for e in bdy if e in xs) % 2 == 1:
                plaq_defects.append((r, c))

    # Star (r,c) coboundary: horiz (r,c,0), (r,(c-1)%3,0), vert (r,c,1), ((r-1)%3,c,1)
    star_defects: list[tuple[int, int]] = []
    for r in range(L):
        for c in range(L):
            star = ((r, c, 0), (r, (c - 1) % L, 0), (r, c, 1), ((r - 1) % L, c, 1))
            if sum(1 for e in star if e in zs) % 2 == 1:
                star_defects.append((r, c))

    union_qubits = sorted(xs | zs)
    return {
        "lattice_distance": 3,
        "plaquette_defects": plaq_defects,
        "star_defects": star_defects,
        "syndrome_weight": len(plaq_defects) + len(star_defects),
        "error_qubit_weight": len(union_qubits),
        "x_weight": len(xs),
        "z_weight": len(zs),
        "clean_syndrome": (len(plaq_defects) == 0 and len(star_defects) == 0),
    }


def _build_d3_single_pauli_lookup() -> dict[tuple[tuple[tuple[int, int], ...], tuple[tuple[int, int], ...]], tuple[tuple[int, int, int], str]]:
    table: dict[tuple[tuple[tuple[int, int], ...], tuple[tuple[int, int], ...]], tuple[tuple[int, int, int], str]] = {}
    for r in range(3):
        for c in range(3):
            for ori in (0, 1):
                q = (r, c, ori)
                for p_lbl, xe, ze in (("X", (q,), ()), ("Z", (), (q,)), ("Y", (q,), (q,))):
                    syn = toric_d3_syndrome_exact_oracle(xe, ze)
                    key = (tuple(syn["plaquette_defects"]), tuple(syn["star_defects"]))
                    table[key] = (q, p_lbl)
    return table


_D3_LOOKUP = _build_d3_single_pauli_lookup()


def certify_cryo_qec_d3_toric(
    x_errors: Sequence[tuple[int, int, int]] = (),
    z_errors: Sequence[tuple[int, int, int]] = (),
) -> dict[str, Any]:
    """Certify `d=3` toric positive-cone `XOR4` QEC decoding and Level-1 idealized standby power.

    Correctly rejects/refutes multi-error weight `>= 2` configurations exceeding the `d=3`
    single-error decoding radius (`t = 1`) and weight-3 noncontractible logical cycles (`0` syndrome).
    """
    oracle = toric_d3_syndrome_exact_oracle(x_errors, z_errors)
    xs = _norm_toric_qubits(x_errors, "x_errors", L=3)
    zs = _norm_toric_qubits(z_errors, "z_errors", L=3)
    w_tot = oracle["error_qubit_weight"]
    syn_key = (tuple(oracle["plaquette_defects"]), tuple(oracle["star_defects"]))
    injective_54 = len(_D3_LOOKUP) == 54

    if w_tot == 0:
        decoded_ok = oracle["clean_syndrome"]
        decoded_pauli: Any = None
        failure_mode = None
        idealized_watts = "0"
    elif w_tot == 1:
        hit = _D3_LOOKUP.get(syn_key)
        true_q = next(iter(xs | zs))
        true_p = "Y" if (true_q in xs and true_q in zs) else ("X" if true_q in xs else "Z")
        decoded_ok = hit == (true_q, true_p)
        decoded_pauli = {"qubit": list(hit[0]), "pauli": hit[1]} if hit is not None else None
        failure_mode = None if decoded_ok else "single_pauli_decode_mismatch"
        idealized_watts = None
    else:
        decoded_ok = False
        decoded_pauli = None
        if oracle["clean_syndrome"]:
            failure_mode = "undetected_logical_or_stabilizer_cycle_zero_syndrome"
        else:
            failure_mode = "multi_error_exceeds_d3_radius_t_eq_1"
        idealized_watts = None

    holds = bool(injective_54 and decoded_ok and w_tot <= 1)
    scope = build_hardware_claim_scope(
        LEVEL_1_IDEALIZED_MATH if w_tot == 0 else LEVEL_2_EXECUTABLE_SIM,
        quiescent_zero_power_reported=(w_tot == 0),
        model_assumptions=(
            "d3_toric_xor4_positive_cone_stabilizer",
            "decoding_radius_t_eq_1",
            "idealized_zero_off_conductance_G_off_eq_0_when_clean",
        ),
    )
    receipt = build_algorithms_semantic_c14_v3_receipt(
        callable_name="certify_cryo_qec_d3_toric",
        theorem_fqn=THEOREM_CRYO_QEC_D3,
        interpretation_tier="algebraic_identity",
        hardware_claim_scope=scope,
        premise_discharge={
            "single_error_radius_t_le_1": {"provenance": "verified", "discharged": w_tot <= 1, "detail": f"error_weight={w_tot}"},
            "exhaustive_54_pauli_injectivity": {"provenance": "verified", "discharged": injective_54, "detail": f"distinct_syndromes={len(_D3_LOOKUP)}"},
            "exact_oracle_recovery": {"provenance": "verified", "discharged": decoded_ok, "detail": f"failure_mode={failure_mode}"},
        },
        summary={
            "error_qubit_weight": w_tot,
            "syndrome_weight": oracle["syndrome_weight"],
            "exhaustive_54_pauli_injective": injective_54,
            "decoded_pauli": decoded_pauli,
            "failure_mode": failure_mode,
            "idealized_level1_standby_watts_exact": idealized_watts,
        },
        measurement_available=True,
        measured_conclusion_holds=holds,
        notes="Level-1 idealized passive zero-off-conductance model; no physical bench or cryo-cooler power claimed.",
    )
    return {
        **oracle,
        "exhaustive_54_pauli_injective": injective_54,
        "decoded_pauli": decoded_pauli,
        "failure_mode": failure_mode,
        "idealized_level1_standby_watts_exact": idealized_watts,
        "hardware_claim_scope": scope,
        "holds": holds,
        "theorem_applicability": receipt["theorem_applicability"],
        "receipt": receipt,
    }


def certify_cryo_qec_d5_cluster_decoder(
    defect_coords: Sequence[tuple[int, int]],
    *,
    lattice_L: int = 5,
) -> dict[str, Any]:
    """Certify `d=5` cryogenic cluster-growth Manhattan pairing (`R82`) with Level-1 power scoping.

    Clean (`0` defects): `0` cluster growth and exact `"0"` Level-1 idealized standby dissipation.
    Pair (`2` defects within `t = 2` Manhattan distance): unique minimum-weight pair annihilation.
    Odd defects, `>= 3` defects, or distance `> 2`: refuted (`holds = False`, beyond `d=5` pairing threshold).
    """
    L = require_int_strict(lattice_L, "lattice_L", min_val=5, max_val=25)
    pts: list[tuple[int, int]] = []
    seen: set[tuple[int, int]] = set()
    for idx, pt in enumerate(defect_coords):
        algo_check(isinstance(pt, (tuple, list)) and len(pt) == 2, "QEC5-PT-SHAPE", f"defect_coords[{idx}] must be (r,c)")
        r = require_int_strict(pt[0], f"defect_coords[{idx}].r", min_val=0, max_val=L - 1)
        c = require_int_strict(pt[1], f"defect_coords[{idx}].c", min_val=0, max_val=L - 1)
        key = (r, c)
        if key in seen:
            seen.remove(key)
        else:
            seen.add(key)
    pts = sorted(seen)
    n_def = len(pts)

    if n_def == 0:
        manhattan_dist = 0
        within_radius = True
        failure_mode = None
        idealized_watts = "0"
    elif n_def == 2:
        (r0, c0), (r1, c1) = pts[0], pts[1]
        dr = min((r1 - r0) % L, (r0 - r1) % L)
        dc = min((c1 - c0) % L, (c0 - c1) % L)
        manhattan_dist = dr + dc
        within_radius = manhattan_dist <= (L - 1) // 2
        failure_mode = None if within_radius else "defect_separation_exceeds_d5_radius_t_eq_2"
        idealized_watts = None
    else:
        manhattan_dist = -1
        within_radius = False
        failure_mode = "odd_or_multi_defect_exceeds_pair_radius_percolation_risk"
        idealized_watts = None

    holds = bool(within_radius)
    scope = build_hardware_claim_scope(
        LEVEL_1_IDEALIZED_MATH if n_def == 0 else LEVEL_2_EXECUTABLE_SIM,
        quiescent_zero_power_reported=(n_def == 0),
        model_assumptions=(
            f"d_eq_{L}_manhattan_cluster_growth",
            f"pairing_radius_t_eq_{(L - 1) // 2}",
            "idealized_zero_off_conductance_G_off_eq_0_when_clean",
        ),
    )
    receipt = build_algorithms_semantic_c14_v3_receipt(
        callable_name="certify_cryo_qec_d5_cluster_decoder",
        theorem_fqn=THEOREM_CRYO_QEC_D5,
        interpretation_tier="algebraic_identity",
        hardware_claim_scope=scope,
        premise_discharge={
            "lattice_distance_ge_5": {"provenance": "verified", "discharged": L >= 5, "detail": f"L={L}"},
            "defects_within_unique_pair_radius": {"provenance": "verified", "discharged": within_radius, "detail": f"n_defects={n_def}, manhattan={manhattan_dist}"},
        },
        summary={
            "lattice_L": L,
            "n_defects": n_def,
            "manhattan_distance": manhattan_dist,
            "within_unique_pair_radius": within_radius,
            "failure_mode": failure_mode,
            "idealized_level1_standby_watts_exact": idealized_watts,
        },
        measurement_available=True,
        measured_conclusion_holds=holds,
        notes="Level-1 idealized passive zero-off-conductance model; no physical bench or cryo-cooler power claimed.",
    )
    return {
        "lattice_L": L,
        "n_defects": n_def,
        "defects": [list(p) for p in pts],
        "manhattan_distance": manhattan_dist,
        "within_unique_pair_radius": within_radius,
        "failure_mode": failure_mode,
        "idealized_level1_standby_watts_exact": idealized_watts,
        "hardware_claim_scope": scope,
        "holds": holds,
        "theorem_applicability": receipt["theorem_applicability"],
        "receipt": receipt,
    }


def pelgrom_ratiometric_exact_oracle(
    g_nom: Any,
    gL_nom: Any,
    u_in: Any,
    v_ref: Any,
    mismatch_delta: Any,
    m_trim: int = 8,
) -> dict[str, Any]:
    """Independent exact `Fraction` Pelgrom ratiometric invariance & autonomous shunt-trim oracle (`R80`)."""
    g_q = require_pos_fraction(g_nom, "g_nom")
    gL_q = require_pos_fraction(gL_nom, "gL_nom")
    u_q = require_pos_fraction(u_in, "u_in")
    v_q = require_pos_fraction(v_ref, "v_ref")
    del_q = require_exact_fraction(mismatch_delta, "mismatch_delta")
    mt = require_int_strict(m_trim, "m_trim", min_val=1, max_val=64)
    algo_check(del_q > Fraction(-1), "PELGROM-DELTA", f"mismatch_delta={del_q} must be > -1 for positive conductances")
    algo_check(v_q < Fraction(1), "PELGROM-VREF", f"v_ref={v_q} must lie in (0, 1)")

    lam = Fraction(1) + del_q
    v_unshunted = u_q / (gL_q + u_q)
    v_unshunted_scaled = (lam * u_q) / (lam * gL_q + lam * u_q)
    common_mode_residual = abs(v_unshunted_scaled - v_unshunted)

    feasible = v_q <= v_unshunted
    if feasible:
        z_cal = (u_q / v_q - gL_q - u_q) / (g_q * Fraction(mt))
        v_achieved = u_q / (gL_q + u_q + g_q * Fraction(mt) * z_cal)
        v_achieved_scaled = (lam * u_q) / (lam * gL_q + lam * u_q + (lam * g_q) * Fraction(mt) * z_cal)
        trim_residual = abs(v_achieved - v_q)
        scaled_trim_residual = abs(v_achieved_scaled - v_q)
    else:
        z_cal = None
        v_achieved = v_unshunted
        trim_residual = v_q - v_unshunted
        scaled_trim_residual = v_q - v_unshunted

    # Fixed-threshold comparator Pelgrom scrap threshold for I_lo=1, I_hi=2 -> Delta_crit = 1/3
    i_lo, i_hi = Fraction(1), Fraction(2)
    fixed_scrap_crit = (i_hi - i_lo) / (i_hi + i_lo)
    fixed_comparator_scraps = abs(del_q) > fixed_scrap_crit
    # Ratiometric bridge with R_lo=1, R_mid=2, R_hi=4 remains exact across arbitrary delta > -1
    r_lo, r_mid, r_hi = Fraction(1), Fraction(2), Fraction(4)
    rat_lo = (lam * r_lo) / (lam * r_lo + lam * r_mid)
    rat_hi = (lam * r_hi) / (lam * r_hi + lam * r_mid)
    ratiometric_bridge_ok = (rat_lo < Fraction(1, 2)) and (Fraction(1, 2) < rat_hi)

    return {
        "common_mode_scale_exact": str(lam),
        "common_mode_residual_exact": str(common_mode_residual),
        "unshunted_ceiling_exact": str(v_unshunted),
        "target_feasible": feasible,
        "z_cal_exact": str(z_cal) if z_cal is not None else None,
        "trim_residual_exact": str(trim_residual),
        "scaled_trim_residual_exact": str(scaled_trim_residual),
        "fixed_comparator_scrap_threshold_exact": str(fixed_scrap_crit),
        "fixed_comparator_scraps_at_delta": fixed_comparator_scraps,
        "ratiometric_bridge_zero_scrap": ratiometric_bridge_ok,
    }


def certify_pelgrom_mismatch_calibration(
    *,
    g_nom: Any = Fraction(11, 32),
    gL_nom: Any = Fraction(1, 2),
    u_in: Any = Fraction(1, 1),
    v_ref: Any = Fraction(1, 2),
    mismatch_delta: Any = Fraction(1, 2),
    m_trim: int = 8,
) -> dict[str, Any]:
    """Certify `R80` Pelgrom `+-50%` analog mismatch invariance & autonomous shunt-trim calibration."""
    oracle = pelgrom_ratiometric_exact_oracle(g_nom, gL_nom, u_in, v_ref, mismatch_delta, m_trim=m_trim)
    holds = bool(
        oracle["target_feasible"]
        and oracle["common_mode_residual_exact"] == "0"
        and oracle["trim_residual_exact"] == "0"
        and oracle["scaled_trim_residual_exact"] == "0"
        and oracle["ratiometric_bridge_zero_scrap"]
    )
    scope = build_hardware_claim_scope(
        LEVEL_2_EXECUTABLE_SIM,
        model_assumptions=(
            "ratiometric_common_mode_conductance_scaling",
            "idealized_positive_conductance_divider",
            "no_physical_silicon_tapeout_claimed",
        ),
    )
    receipt = build_algorithms_semantic_c14_v3_receipt(
        callable_name="certify_pelgrom_mismatch_calibration",
        theorem_fqn=THEOREM_PELGROM,
        interpretation_tier="algebraic_identity",
        hardware_claim_scope=scope,
        premise_discharge={
            "positive_scaled_conductance": {"provenance": "verified", "discharged": True, "detail": f"lam={oracle['common_mode_scale_exact']}"},
            "target_within_unshunted_ceiling": {"provenance": "verified", "discharged": bool(oracle["target_feasible"]), "detail": f"ceil={oracle['unshunted_ceiling_exact']}"},
            "zero_trim_residual": {"provenance": "verified", "discharged": oracle["trim_residual_exact"] == "0", "detail": f"res={oracle['trim_residual_exact']}"},
        },
        summary={
            "common_mode_residual_exact": oracle["common_mode_residual_exact"],
            "trim_residual_exact": oracle["trim_residual_exact"],
            "scaled_trim_residual_exact": oracle["scaled_trim_residual_exact"],
            "target_feasible": oracle["target_feasible"],
            "fixed_comparator_scraps_at_delta": oracle["fixed_comparator_scraps_at_delta"],
            "ratiometric_bridge_zero_scrap": oracle["ratiometric_bridge_zero_scrap"],
        },
        measurement_available=True,
        measured_conclusion_holds=holds,
        notes="Level-1/2 idealized analog conductance model; no physical silicon bench measurements claimed.",
    )
    return {
        **oracle,
        "hardware_claim_scope": scope,
        "holds": holds,
        "theorem_applicability": receipt["theorem_applicability"],
        "receipt": receipt,
    }


__all__ = [
    "THEOREM_CRYO_QEC_D3",
    "THEOREM_CRYO_QEC_D5",
    "THEOREM_PELGROM",
    "toric_d3_syndrome_exact_oracle",
    "certify_cryo_qec_d3_toric",
    "certify_cryo_qec_d5_cluster_decoder",
    "pelgrom_ratiometric_exact_oracle",
    "certify_pelgrom_mismatch_calibration",
]
