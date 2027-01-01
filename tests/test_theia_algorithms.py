"""Comprehensive unittest suite for `theia-algorithms` (`v0.1.0`) — zero bare `assert`s."""
from __future__ import annotations

from fractions import Fraction
import math
import unittest

import numpy as np
from theia_dynamics.core.schema import CircuitTerm

import theia_algorithms as ta


class TestTheiaAlgorithms(unittest.TestCase):
    def test_01_flow_maxflow_edge_cases_and_refusals(self) -> None:
        # Normal diamond with cycle & parallel edges
        res = ta.solve_backpressured_max_flow(4, [(0, 1, 3), (0, 1, 2), (1, 2, 4), (2, 1, 2), (1, 3, 2), (2, 3, 5)], 0, 3)
        self.assertTrue(res["holds"])
        self.assertEqual(res["max_flow_exact"], "5")
        self.assertEqual(res["min_cut_capacity_exact"], "5")
        self.assertTrue(ta.verify_algorithms_semantic_c14_v3_receipt(res["receipt"]))

        # Disconnected & zero-capacity graph
        disc = ta.solve_backpressured_max_flow(4, [(0, 1, 5), (1, 2, 0), (2, 3, 5)], 0, 3)
        self.assertTrue(disc["holds"])
        self.assertEqual(disc["max_flow_exact"], "0")

        # Adversarial refusals: negative cap, bool, NaN, source==sink
        with self.assertRaises(ta.AlgorithmsRefusal):
            ta.solve_backpressured_max_flow(3, [(0, 1, -1)], 0, 2)
        with self.assertRaises(ta.AlgorithmsRefusal):
            ta.solve_backpressured_max_flow(3, [(0, 1, True)], 0, 2)
        with self.assertRaises(ta.AlgorithmsRefusal):
            ta.solve_backpressured_max_flow(3, [(0, 1, float("nan"))], 0, 2)
        with self.assertRaises(ta.AlgorithmsRefusal):
            ta.solve_backpressured_max_flow(3, [(0, 1, 1)], 1, 1)

        cx = ta.demonstrate_blind_splitter_overflow_counterexample()
        self.assertTrue(cx["overflow_occurred"])

    def test_02_bidirectional_shortest_path_and_disconnected_zero_power(self) -> None:
        res = ta.solve_bidirectional_shortest_path(6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (1, 4)], 0, 5)
        self.assertTrue(res["holds"])
        self.assertEqual(res["hops"], 3)
        self.assertLessEqual(res["bidirectional_depth"], 2)

        disc = ta.solve_bidirectional_shortest_path(4, [(0, 1), (2, 3)], 0, 3)
        self.assertTrue(disc["holds"])
        self.assertFalse(disc["reachable"])
        self.assertEqual(disc["idealized_disconnected_corridor_watts_exact"], "0")
        self.assertEqual(disc["receipt"]["hardware_claim_scope"]["level"], ta.LEVEL_1_IDEALIZED_MATH)
        self.assertFalse(disc["receipt"]["hardware_claim_scope"]["physical_bench_measured"])

        with self.assertRaises(ta.AlgorithmsRefusal):
            ta.dijkstra_exact_oracle(3, [(0, 1, -2)], 0, 2)

    def test_03_horn_sat_unsat_and_stratified_datalog(self) -> None:
        n_v, cls = ta.parse_horn_clauses_text("x0; x0 => x1; x1 => FALSE")
        unsat = ta.solve_horn_sat_certified(n_v, cls)
        self.assertTrue(unsat["holds"])
        self.assertFalse(unsat["is_sat"])
        self.assertEqual(unsat["minimal_true_vars"], [0, 1])

        empty_sat = ta.solve_horn_sat_certified(3, [])
        self.assertTrue(empty_sat["holds"])
        self.assertTrue(empty_sat["is_sat"])
        self.assertEqual(empty_sat["minimal_true_vars"], [])

        # >3 premises Tseitin split
        deep = ta.solve_horn_sat_certified(5, [
            ta.HornClause((), 0), ta.HornClause((), 1), ta.HornClause((), 2), ta.HornClause((), 3),
            ta.HornClause((0, 1, 2, 3), 4),
        ])
        self.assertTrue(deep["holds"])
        self.assertEqual(deep["minimal_true_vars"], [0, 1, 2, 3, 4])

        with self.assertRaises(ta.AlgorithmsRefusal):
            ta.parse_horn_clauses_text("x0 | x1")
        with self.assertRaises(ta.AlgorithmsRefusal):
            ta.solve_horn_sat_certified(True, [])  # type: ignore[arg-type]

        nh = ta.demonstrate_non_horn_frustration_counterexample()
        self.assertTrue(nh["frustrated_oscillation_confirmed"])

        dl = ta.solve_stratified_datalog_certified(4, [(0, 1), (1, 2), (2, 0), (2, 3)], [(0, 3), (3, 0)])
        self.assertTrue(dl["holds"])
        self.assertEqual(dl["derived_antijoin"], {"0,3": False, "3,0": True})

    def test_04_viterbi_ties_forbidden_and_greedy_trap(self) -> None:
        # Tied paths: both [0, 0] and [1, 1] score 4 -> lex smallest [0, 0], optimal_path_count == 2
        tied = ta.solve_viterbi_trellis_certified([1, 1], [[2, 0], [0, 2]], [[1, 1], [0, 0]])
        self.assertTrue(tied["holds"])
        self.assertTrue(tied["has_ties"])
        self.assertEqual(tied["optimal_path_count"], 2)
        self.assertEqual(tied["best_path"], [0, 0])

        # All transitions forbidden -> infeasible, zero NaNs
        infeas = ta.solve_viterbi_trellis_certified([0, 0], [[1, 1], [1, 1]], [[1, 1], [1, 1]], forbidden_mask=[[True, True], [True, True]])
        self.assertFalse(infeas["feasible"])
        self.assertFalse(infeas["holds"])

        with self.assertRaises(ta.AlgorithmsRefusal):
            ta.solve_viterbi_trellis_certified([0, 0], [[1], [1, 1]], [[1, 1]])
        with self.assertRaises(ta.AlgorithmsRefusal):
            ta.solve_viterbi_trellis_certified([True, 0], [[1, 1], [1, 1]], [[1, 1]])

        trap = ta.demonstrate_greedy_emission_trap_counterexample()
        self.assertTrue(trap["viterbi_strictly_beats_greedy"])

    def test_05_pearl_do_cycle_refusal_and_cbf_shield(self) -> None:
        # Cycle MUST be refused fail-closed
        with self.assertRaises(ta.AlgorithmsRefusal):
            ta.certify_pearl_do_intervention(["A", "B"], [("A", "B"), ("B", "A")], {"A": 1, "B": 1}, {}, {"A": 0}, "B")
        with self.assertRaises(ta.AlgorithmsRefusal):
            ta.certify_pearl_do_intervention(["A"], [("A", "A")], {"A": 1}, {}, {"A": 0}, "A")

        res = ta.certify_pearl_do_intervention(
            ["U", "X", "Y"], [("U", "X"), ("U", "Y"), ("X", "Y")],
            {"U": 3, "X": 1, "Y": 0}, {("U", "X"): 2, ("U", "Y"): 4, ("X", "Y"): -1},
            {"X": 0}, "Y",
        )
        self.assertTrue(res["holds"])
        self.assertTrue(res["zero_non_descendant_collateral"])
        self.assertEqual(res["observational_exact"]["U"], res["interventional_exact"]["U"])

        simp = ta.demonstrate_simpson_backdoor_sign_reversal_counterexample()
        self.assertTrue(simp["sign_reversal_confirmed"] and simp["identity_holds"])

        cbf = ta.synthesize_qp_free_cbf_shield_certified(Fraction(8), Fraction(1, 3))
        self.assertTrue(cbf["holds"] and cbf["zero_interior_invasiveness"] and cbf["minimality_ok"])
        with self.assertRaises(ta.AlgorithmsRefusal):
            ta.synthesize_qp_free_cbf_shield_certified(Fraction(8), Fraction(0))

    def test_06_distributed_tdma_quorum_and_bft(self) -> None:
        self.assertTrue(ta.certify_tdma_symmetry_breaking(3)["holds"])
        tree = ta.certify_gain_restored_quorum_tree(3)
        self.assertTrue(tree["holds"])
        self.assertEqual(tree["tree_latency_2L_minus_1"], 5)
        bft = ta.certify_bft_sync_vs_async_commit(2)
        self.assertTrue(bft["holds"] and bft["async_skew_forgery_witness"]["async_frozen_relay_root_committed"])

    def test_07_cryo_qec_multi_error_and_pelgrom_scoping(self) -> None:
        clean = ta.certify_cryo_qec_d3_toric()
        self.assertTrue(clean["holds"])
        self.assertEqual(clean["idealized_level1_standby_watts_exact"], "0")
        self.assertFalse(clean["hardware_claim_scope"]["physical_bench_measured"])
        self.assertEqual(clean["hardware_claim_scope"]["zero_power_scope_level"], ta.LEVEL_1_IDEALIZED_MATH)

        # Single Y error uniquely decoded
        y_err = ta.certify_cryo_qec_d3_toric(x_errors=((2, 1, 1),), z_errors=((2, 1, 1),))
        self.assertTrue(y_err["holds"])
        self.assertEqual(y_err["decoded_pauli"], {"qubit": [2, 1, 1], "pauli": "Y"})

        # Weight-2 multi-error beyond d=3 radius MUST be refuted
        w2 = ta.certify_cryo_qec_d3_toric(x_errors=((0, 0, 0), (1, 1, 1)))
        self.assertFalse(w2["holds"])
        self.assertEqual(w2["receipt"]["certificate_status"], "refuted")

        # Weight-3 noncontractible logical loop -> 0 syndrome, refuted
        w3 = ta.certify_cryo_qec_d3_toric(x_errors=((0, 0, 1), (0, 1, 1), (0, 2, 1)))
        self.assertFalse(w3["holds"])
        self.assertTrue(w3["clean_syndrome"])

        # d=5 cluster: clean ok, dist-2 pair ok, dist-4 / 3-defect refuted
        self.assertTrue(ta.certify_cryo_qec_d5_cluster_decoder(())["holds"])
        self.assertTrue(ta.certify_cryo_qec_d5_cluster_decoder(((0, 0), (1, 1)))["holds"])
        self.assertFalse(ta.certify_cryo_qec_d5_cluster_decoder(((0, 0), (2, 2)))["holds"])
        self.assertFalse(ta.certify_cryo_qec_d5_cluster_decoder(((0, 0), (0, 1), (0, 2)))["holds"])

        # Pelgrom +-50% ok, infeasible target refuted, delta <= -1 refused
        p_ok = ta.certify_pelgrom_mismatch_calibration(mismatch_delta=Fraction(-1, 2))
        self.assertTrue(p_ok["holds"] and p_ok["fixed_comparator_scraps_at_delta"])
        p_inf = ta.certify_pelgrom_mismatch_calibration(v_ref=Fraction(9, 10))
        self.assertFalse(p_inf["holds"])
        with self.assertRaises(ta.AlgorithmsRefusal):
            ta.certify_pelgrom_mismatch_calibration(mismatch_delta=Fraction(-1))

    def test_08_c5_hamming_ldpc_ag23_kirchhoff_and_tamper(self) -> None:
        self.assertTrue(ta.certify_c5_zero_error_capacity(4)["holds"])
        self.assertTrue(ta.demonstrate_c5_confusable_tie_counterexample()["ambiguous_tie_confirmed"])
        self.assertTrue(ta.certify_hamming74_ecc((1, 1, 0, 1), (3,))["holds"])
        self.assertFalse(ta.certify_hamming74_ecc((1, 1, 0, 1), (1, 3))["holds"])
        self.assertTrue(ta.certify_tanner_ldpc_ecc((0, 9))["holds"])

        # AG(2,3): 2-sparse ok, sub-threshold refuted, 3-sparse ghost refuted
        self.assertTrue(ta.certify_ag23_compressed_sensing((0, 4))["holds"])
        sub = ta.certify_ag23_compressed_sensing((0,), amplitudes=(Fraction(1, 10),))
        self.assertFalse(sub["holds"])
        self.assertEqual(sub["failure_mode"], "sub_threshold_amplitude_quenched_by_deadzone")
        # 3 vertical lines cover all 9 points -> all 9 non-vertical lines ignite as ghosts!
        ghost = ta.certify_ag23_compressed_sensing((0, 1, 2))
        self.assertFalse(ghost["holds"])
        self.assertEqual(ghost["failure_mode"], "ghost_support_exceeds_order3_2sparse_bound")

        # Kirchhoff passive vs negative edge refusal + Level-4 refusal + tamper check
        kcl = ta.certify_passive_kirchhoff_crossbar([[CircuitTerm(+1, 8, (0, 0))]], z=[Fraction(0)], u=[Fraction(0)])
        self.assertTrue(kcl["holds"])
        self.assertEqual(kcl["idealized_total_joule_watts_exact"], "0")
        kcl_neg = ta.certify_passive_kirchhoff_crossbar([[CircuitTerm(-1, 8, (0,))]], z=[Fraction(1, 2)], u=[Fraction(0)])
        self.assertFalse(kcl_neg["holds"])

        with self.assertRaises(ta.AlgorithmsRefusal):
            ta.build_hardware_claim_scope(ta.LEVEL_4_PHYSICAL_BENCH)

        tampered = dict(kcl["receipt"])
        tampered["holds"] = False
        with self.assertRaises(ta.AlgorithmsRefusal):
            ta.verify_algorithms_semantic_c14_v3_receipt(tampered)

        # B4-05 empty premises refused + B4-15/16 re-hashed non-bool/status/overclaim tampers refused
        with self.assertRaises(ta.AlgorithmsRefusal):
            ta.build_algorithms_semantic_c14_v3_receipt(
                callable_name="t",
                theorem_fqn=ta.THEOREM_FLOW_MINCUT,
                interpretation_tier="algebraic_identity",
                hardware_claim_scope=ta.build_hardware_claim_scope(ta.LEVEL_2_EXECUTABLE_SIM),
                premise_discharge={},
                summary={"x": "0"},
            )
        import hashlib, json as _json
        def _rehash(rc: dict) -> dict:
            body = {k: v for k, v in rc.items() if k != "receipt_sha256"}
            rc2 = dict(body)
            rc2["receipt_sha256"] = hashlib.sha256(_json.dumps(body, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()
            return rc2
        for bad_patch in (
            {"holds": 1},
            {"certificate_status": "bounded_incomplete"},
            {"premise_discharge": {}},
            {"theorem_module": "TheiaAlgorithms.WrongMod"},
            {"hardware_claim_scope": {**kcl["receipt"]["hardware_claim_scope"], "cmos_subthreshold_or_cryo_cooler_zero_claimed": True}},
            {"hardware_claim_scope": {**kcl["receipt"]["hardware_claim_scope"], "physical_bench_claim": "measured"}},
            {"summary": {"var_total": "1"}},
            {"summary": {"VAR_TOTAL": "1"}},
            {"summary": {"note": "proves zero physical CMOS leakage and 0.0 W cryo-cooler power"}},
            {"summary": {"note": "establishes generalization bound"}},
            {"notes": "Establishes probabilistic variance"},
        ):
            forged = _rehash({**kcl["receipt"], **bad_patch})
            with self.assertRaises(ta.AlgorithmsRefusal):
                ta.verify_algorithms_semantic_c14_v3_receipt(forged)

        # Full 10-family suite passes
        self.assertTrue(ta.run_all_ten_family_demos()["all_pass"])


if __name__ == "__main__":
    unittest.main()
