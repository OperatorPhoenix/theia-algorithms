"""Ten fast, domain-specific reproducible demonstrations for `theia-algorithms` (`v0.1.0`)."""
from __future__ import annotations

from fractions import Fraction
from typing import Any

from theia_dynamics.core.schema import CircuitTerm

from .causal_and_control import (
    certify_pearl_do_intervention,
    demonstrate_simpson_backdoor_sign_reversal_counterexample,
    demonstrate_unshielded_cbf_breach_counterexample,
    synthesize_qp_free_cbf_shield_certified,
)
from .coding_sensing_kirchhoff import (
    certify_ag23_compressed_sensing,
    certify_c5_zero_error_capacity,
    certify_hamming74_ecc,
    certify_passive_kirchhoff_crossbar,
    certify_tanner_ldpc_ecc,
    demonstrate_c5_confusable_tie_counterexample,
)
from .deduction_and_inference import (
    HornClause,
    demonstrate_greedy_emission_trap_counterexample,
    demonstrate_non_horn_frustration_counterexample,
    solve_horn_sat_certified,
    solve_stratified_datalog_certified,
    solve_viterbi_trellis_certified,
)
from .distributed_and_bft import (
    certify_bft_sync_vs_async_commit,
    certify_gain_restored_quorum_tree,
    certify_tdma_symmetry_breaking,
)
from .flow_and_routing import (
    demonstrate_blind_splitter_overflow_counterexample,
    solve_backpressured_max_flow,
    solve_bidirectional_shortest_path,
)
from .hardware_qec_pelgrom import (
    certify_cryo_qec_d3_toric,
    certify_cryo_qec_d5_cluster_decoder,
    certify_pelgrom_mismatch_calibration,
)
from .semantic_c14 import verify_algorithms_semantic_c14_v3_receipt


def run_all_ten_family_demos() -> dict[str, Any]:
    """Run all 10 algorithm & hardware demonstrations plus planted counterexamples and verify every C14 v3 receipt."""
    r01 = solve_backpressured_max_flow(4, [(0, 1, 5), (0, 2, 4), (1, 2, 2), (1, 3, 3), (2, 3, 6)], 0, 3)
    c01 = demonstrate_blind_splitter_overflow_counterexample()

    r02 = solve_bidirectional_shortest_path(6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5)], 0, 3)
    r02_disc = solve_bidirectional_shortest_path(4, [(0, 1), (2, 3)], 0, 3)

    r03_h = solve_horn_sat_certified(3, [HornClause((), 0), HornClause((0,), 1), HornClause((0, 1), 2)])
    c03_h = demonstrate_non_horn_frustration_counterexample()
    r03_d = solve_stratified_datalog_certified(5, [(0, 1), (1, 2), (2, 3), (3, 4)], [(0, 4), (4, 0)])

    r04 = solve_viterbi_trellis_certified([0, 0], [[1, 2], [2, 1]], [[1, 1], [1, 1]])
    c04 = demonstrate_greedy_emission_trap_counterexample()

    r05 = certify_pearl_do_intervention(
        ["U", "X", "Y"], [("U", "X"), ("U", "Y"), ("X", "Y")],
        {"U": 2, "X": 0, "Y": 0}, {("U", "X"): 1, ("U", "Y"): 3, ("X", "Y"): -2},
        {"X": 5}, "Y",
    )
    c05 = demonstrate_simpson_backdoor_sign_reversal_counterexample()

    r06 = synthesize_qp_free_cbf_shield_certified(Fraction(8), Fraction(1, 3))
    c06 = demonstrate_unshielded_cbf_breach_counterexample()

    r07_tdma = certify_tdma_symmetry_breaking(3)
    r07_tree = certify_gain_restored_quorum_tree(3)
    r07_bft = certify_bft_sync_vs_async_commit(1)

    r08_d3_clean = certify_cryo_qec_d3_toric()
    r08_d3_err = certify_cryo_qec_d3_toric(x_errors=((1, 2, 0),))
    r08_d3_multi = certify_cryo_qec_d3_toric(x_errors=((0, 0, 0), (1, 1, 1)))
    r08_d5 = certify_cryo_qec_d5_cluster_decoder(((0, 0), (1, 1)))

    r09 = certify_pelgrom_mismatch_calibration(mismatch_delta=Fraction(1, 2))

    r10_c5 = certify_c5_zero_error_capacity(2)
    c10_c5 = demonstrate_c5_confusable_tie_counterexample()
    r10_ham = certify_hamming74_ecc((1, 0, 1, 1), flip_indices=(4,))
    r10_ham2 = certify_hamming74_ecc((1, 0, 1, 1), flip_indices=(1, 4))
    r10_ldpc = certify_tanner_ldpc_ecc((2, 11))
    r10_cs = certify_ag23_compressed_sensing((0, 4))
    r10_cs_sub = certify_ag23_compressed_sensing((0,), amplitudes=(Fraction(1, 10),))
    r10_kcl = certify_passive_kirchhoff_crossbar([[CircuitTerm(+1, 8, (0, 0))]], z=[Fraction(0)], u=[Fraction(0)])

    all_receipts = [
        r01["receipt"], r02["receipt"], r02_disc["receipt"], r03_h["receipt"], r03_d["receipt"],
        r04["receipt"], r05["receipt"], r06["receipt"], r07_tdma["receipt"], r07_tree["receipt"],
        r07_bft["receipt"], r08_d3_clean["receipt"], r08_d3_err["receipt"], r08_d3_multi["receipt"],
        r08_d5["receipt"], r09["receipt"], r10_c5["receipt"], r10_ham["receipt"], r10_ham2["receipt"],
        r10_ldpc["receipt"], r10_cs["receipt"], r10_cs_sub["receipt"], r10_kcl["receipt"],
    ]
    receipts_verified = sum(1 for rc in all_receipts if verify_algorithms_semantic_c14_v3_receipt(rc))
    positive_ok = all([
        r01["holds"], r02["holds"], r02_disc["holds"], r03_h["holds"], r03_d["holds"],
        r04["holds"], r05["holds"], r06["holds"], r07_tdma["holds"], r07_tree["holds"],
        r07_bft["holds"], r08_d3_clean["holds"], r08_d3_err["holds"], r08_d5["holds"],
        r09["holds"], r10_c5["holds"], r10_ham["holds"], r10_ldpc["holds"], r10_cs["holds"], r10_kcl["holds"],
    ])
    counterexamples_ok = all([
        c01["overflow_occurred"], c03_h["frustrated_oscillation_confirmed"],
        c04["viterbi_strictly_beats_greedy"], c05["sign_reversal_confirmed"],
        c06["breached"], c10_c5["ambiguous_tie_confirmed"],
        not r08_d3_multi["holds"], not r10_ham2["holds"], not r10_cs_sub["holds"],
    ])
    return {
        "all_pass": bool(positive_ok and counterexamples_ok and receipts_verified == len(all_receipts)),
        "families_covered": 10,
        "receipts_verified": receipts_verified,
        "receipts_total": len(all_receipts),
        "positive_ok": positive_ok,
        "counterexamples_ok": counterexamples_ok,
    }


__all__ = ["run_all_ten_family_demos"]
