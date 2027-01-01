"""Family 10: Zero-Error `C_5` Capacity, Hamming `[7,4,3]`, Girth-6 Tanner LDPC, `AG(2,3)` CS & Passive Kirchhoff Crossbars.

Pairs exact combinatorial/GF(2)/rational reference oracles with positive-cone hypergraph circuits,
planted failure/converse witnesses, and strict Level-1..3 hardware claim scoping (`physical_bench_measured = False`).
"""
from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction
from typing import Any

from theia_dynamics.core.schema import CircuitTerm, G_EXACT, GL_EXACT

from .admission import (
    algo_check,
    require_exact_fraction,
    require_int_strict,
    require_nonneg_fraction,
)
from .scoping import (
    LEVEL_1_IDEALIZED_MATH,
    LEVEL_2_EXECUTABLE_SIM,
    LEVEL_3_BEHAVIORAL_RTL,
    build_hardware_claim_scope,
)
from .semantic_c14 import build_algorithms_semantic_c14_v3_receipt

THEOREM_HAMMING = (
    "TheiaAlgorithms.CodingSensingAndKirchhoff."
    "c10a_04_hamming74_order3_syndrome_intersection_clean_zero_disturb_and_rate_advantage"
)
THEOREM_CS_2SPARSE = (
    "TheiaAlgorithms.CodingSensingAndKirchhoff."
    "c10a_05_order3_2sparse_zero_ghost_and_explaining_away_deadzone"
)
THEOREM_CS_COHERENCE_HAMMING = (
    "TheiaAlgorithms.CodingSensingAndKirchhoff."
    "c10a_07_donoho_elad_coherence_uniqueness_and_hamming_two_bit_aliasing_converse"
)
THEOREM_C5_LDPC_KCL = (
    "TheiaAlgorithms.CodingSensingAndKirchhoff."
    "ta_c5_zero_error_tanner_ldpc_and_passive_kirchhoff_divider"
)

C5_SHANNON_CODE: tuple[tuple[int, int], ...] = (
    (0, 0),
    (1, 2),
    (2, 4),
    (3, 1),
    (4, 3),
)


def _c5_possible(x: int, y: int) -> bool:
    return y == x or y == (x + 1) % 5


def certify_c5_zero_error_capacity(
    codeword_idx: int = 0,
    observed_pair: tuple[int, int] | None = None,
) -> dict[str, Any]:
    """Certify Shannon pentagon `C_5` 2-symbol 5-codeword zero-error decoding (`R63`)."""
    c_idx = require_int_strict(codeword_idx, "codeword_idx", min_val=0, max_val=4)
    cw = C5_SHANNON_CODE[c_idx]
    if observed_pair is None:
        obs = cw
    else:
        algo_check(isinstance(observed_pair, (tuple, list)) and len(observed_pair) == 2, "C5-OBS-SHAPE", "observed_pair must be (y0, y1)")
        obs = (
            require_int_strict(observed_pair[0], "observed_pair[0]", min_val=0, max_val=4),
            require_int_strict(observed_pair[1], "observed_pair[1]", min_val=0, max_val=4),
        )

    # Independent confusion-graph oracle: check all 5^2 received pairs have <= 1 consistent codeword
    all_pairs_disjoint = True
    for y0 in range(5):
        for y1 in range(5):
            hits = [
                k for k, (a, b) in enumerate(C5_SHANNON_CODE)
                if _c5_possible(a, y0) and _c5_possible(b, y1)
            ]
            if len(hits) > 1:
                all_pairs_disjoint = False

    candidates = [
        k for k, (a, b) in enumerate(C5_SHANNON_CODE)
        if _c5_possible(a, obs[0]) and _c5_possible(b, obs[1])
    ]
    unique_decoded = len(candidates) == 1 and candidates[0] == c_idx
    holds = bool(all_pairs_disjoint and unique_decoded)

    scope = build_hardware_claim_scope(
        LEVEL_2_EXECUTABLE_SIM,
        model_assumptions=("shannon_pentagon_c5_2symbol_block", "independent_confusion_graph_oracle"),
    )
    receipt = build_algorithms_semantic_c14_v3_receipt(
        callable_name="certify_c5_zero_error_capacity",
        theorem_fqn=THEOREM_C5_LDPC_KCL,
        interpretation_tier="algebraic_identity",
        hardware_claim_scope=scope,
        premise_discharge={
            "c5_five_codewords_disjoint_outputs": {"provenance": "verified", "discharged": all_pairs_disjoint, "detail": "25/25 output pairs unique"},
            "observed_pair_consistent_with_codeword": {"provenance": "verified", "discharged": unique_decoded, "detail": f"candidates={candidates}"},
        },
        summary={
            "codeword_idx": c_idx,
            "codeword": list(cw),
            "observed_pair": list(obs),
            "decoded_candidates": candidates,
            "all_25_output_pairs_disjoint": all_pairs_disjoint,
            "unique_zero_error_decoded": unique_decoded,
        },
        measurement_available=True,
        measured_conclusion_holds=holds,
    )
    return {
        "codeword_idx": c_idx,
        "codeword": list(cw),
        "observed_pair": list(obs),
        "decoded_candidates": candidates,
        "all_25_output_pairs_disjoint": all_pairs_disjoint,
        "unique_zero_error_decoded": unique_decoded,
        "holds": holds,
        "theorem_applicability": receipt["theorem_applicability"],
        "receipt": receipt,
    }


def demonstrate_c5_confusable_tie_counterexample() -> dict[str, Any]:
    """Exact `R63` converse: confusable symbols `0` and `4` both produce output `0`, forcing an ambiguous tie."""
    shared_y = 0
    possible_from_0 = _c5_possible(0, shared_y)
    possible_from_4 = _c5_possible(4, shared_y)
    return {
        "counterexample": "r63_c5_confusable_symbol_tie",
        "symbol_a": 0,
        "symbol_b": 4,
        "shared_output": shared_y,
        "ambiguous_tie_confirmed": (possible_from_0 and possible_from_4),
    }


def _hamming74_encode_exact(msg4: Sequence[int]) -> tuple[int, int, int, int, int, int, int]:
    algo_check(isinstance(msg4, (tuple, list)) and len(msg4) == 4, "HAM-MSG-LEN", "msg4 must be 4 bits")
    bits = [require_int_strict(b, f"msg4[{i}]", min_val=0, max_val=1) for i, b in enumerate(msg4)]
    d1, d2, d3, d4 = bits
    p1 = (d1 ^ d2 ^ d4) & 1
    p2 = (d1 ^ d3 ^ d4) & 1
    p4 = (d2 ^ d3 ^ d4) & 1
    return (p1, p2, d1, p4, d2, d3, d4)


def _hamming74_syndrome_and_correct(rx: tuple[int, ...]) -> tuple[tuple[int, int, int], tuple[int, ...]]:
    s1 = rx[0] ^ rx[2] ^ rx[4] ^ rx[6]
    s2 = rx[1] ^ rx[2] ^ rx[5] ^ rx[6]
    s4 = rx[3] ^ rx[4] ^ rx[5] ^ rx[6]
    pos = s1 + 2 * s2 + 4 * s4  # 1..7 if single error, 0 if clean
    corr = list(rx)
    if pos > 0:
        corr[pos - 1] ^= 1
    return (s1, s2, s4), tuple(corr)


def certify_hamming74_ecc(
    msg4: Sequence[int],
    flip_indices: Sequence[int] = (),
) -> dict[str, Any]:
    """Certify Hamming `[7,4,3]` single-bit recovery (`128/128`) and refute `>= 2`-bit aliasing (`R44`)."""
    cw = _hamming74_encode_exact(msg4)
    flips: set[int] = set()
    for idx, pos in enumerate(flip_indices):
        p = require_int_strict(pos, f"flip_indices[{idx}]", min_val=0, max_val=6)
        if p in flips:
            flips.remove(p)
        else:
            flips.add(p)
    rx = tuple(cw[i] ^ (1 if i in flips else 0) for i in range(7))
    syn, corrected = _hamming74_syndrome_and_correct(rx)
    exact_recovered = corrected == cw
    n_flips = len(flips)
    failure_mode = None if exact_recovered else "two_or_more_bit_syndrome_aliasing_miscorrection"
    holds = bool(n_flips <= 1 and exact_recovered)

    # Exhaustive 128/128 check (16 messages x 8 error patterns: 0-bit + 7 single-bit)
    exhaustive_ok = True
    for m_int in range(16):
        m_bits = ((m_int >> 0) & 1, (m_int >> 1) & 1, (m_int >> 2) & 1, (m_int >> 3) & 1)
        c0 = _hamming74_encode_exact(m_bits)
        if _hamming74_syndrome_and_correct(c0)[1] != c0:
            exhaustive_ok = False
        for e in range(7):
            ce = tuple(c0[i] ^ (1 if i == e else 0) for i in range(7))
            if _hamming74_syndrome_and_correct(ce)[1] != c0:
                exhaustive_ok = False

    fqn = THEOREM_HAMMING if n_flips <= 1 else THEOREM_CS_COHERENCE_HAMMING
    scope = build_hardware_claim_scope(
        LEVEL_2_EXECUTABLE_SIM,
        model_assumptions=("hamming_7_4_3_minimum_distance_3", "single_error_radius_t_eq_1"),
    )
    receipt = build_algorithms_semantic_c14_v3_receipt(
        callable_name="certify_hamming74_ecc",
        theorem_fqn=fqn,
        interpretation_tier="algebraic_identity",
        hardware_claim_scope=scope,
        premise_discharge={
            "flip_weight_le_1": {"provenance": "verified", "discharged": n_flips <= 1, "detail": f"n_flips={n_flips}"},
            "exhaustive_128_single_error_recovery": {"provenance": "verified", "discharged": exhaustive_ok, "detail": "16x8 checked"},
            "codeword_recovered_exact": {"provenance": "verified", "discharged": exact_recovered, "detail": f"syndrome={syn}"},
        },
        summary={
            "codeword": list(cw),
            "received": list(rx),
            "syndrome": list(syn),
            "corrected": list(corrected),
            "n_flips": n_flips,
            "exact_recovered": exact_recovered,
            "exhaustive_128_ok": exhaustive_ok,
            "failure_mode": failure_mode,
        },
        measurement_available=True,
        measured_conclusion_holds=holds,
    )
    return {
        "codeword": list(cw),
        "received": list(rx),
        "syndrome": list(syn),
        "corrected": list(corrected),
        "n_flips": n_flips,
        "exact_recovered": exact_recovered,
        "exhaustive_128_ok": exhaustive_ok,
        "failure_mode": failure_mode,
        "holds": holds,
        "theorem_applicability": receipt["theorem_applicability"],
        "receipt": receipt,
    }


def certify_tanner_ldpc_ecc(
    corrupted_bits: Sequence[int] = (2, 11),
    *,
    base_bit: int = 0,
) -> dict[str, Any]:
    """Certify girth-6 circulant `{0,1,3,7} mod 16` Tanner LDPC 1- & 2-bit recovery (`R64`)."""
    n_vars = 16
    offsets = (0, 1, 3, 7)
    bb = require_int_strict(base_bit, "base_bit", min_val=0, max_val=1)
    flips: set[int] = set()
    for idx, b in enumerate(corrupted_bits):
        v = require_int_strict(b, f"corrupted_bits[{idx}]", min_val=0, max_val=n_vars - 1)
        if v in flips:
            flips.remove(v)
        else:
            flips.add(v)

    cw = [bb] * n_vars
    rx = [cw[i] ^ (1 if i in flips else 0) for i in range(n_vars)]
    check_vars = [[(c + off) % n_vars for off in offsets] for c in range(n_vars)]
    var_checks: list[list[int]] = [[] for _ in range(n_vars)]
    for c, vs in enumerate(check_vars):
        for v in vs:
            var_checks[v].append(c)

    # Independent exact 1-round 3-of-4 majority-vote Tanner bit-flip decoder
    syndromes = [sum(rx[v] for v in check_vars[c]) % 2 for c in range(n_vars)]
    flipped_by_dec = [
        v for v in range(n_vars)
        if sum(syndromes[c] for c in var_checks[v]) >= 3
    ]
    decoded = [rx[v] ^ (1 if v in flipped_by_dec else 0) for v in range(n_vars)]
    exact_recovered = decoded == cw
    is_even_stopping_set = (len(flips) > 0) and all(s == 0 for s in syndromes)
    failure_mode = None
    if not exact_recovered:
        failure_mode = "even_intersection_stopping_set_zero_syndrome_trap" if is_even_stopping_set else "multi_error_exceeds_one_round_quorum_capacity"
    holds = bool(len(flips) <= 2 and exact_recovered)

    scope = build_hardware_claim_scope(
        LEVEL_2_EXECUTABLE_SIM,
        model_assumptions=("girth6_4regular_circulant_tanner", "3_of_4_syndrome_quorum_bitflip"),
    )
    receipt = build_algorithms_semantic_c14_v3_receipt(
        callable_name="certify_tanner_ldpc_ecc",
        theorem_fqn=THEOREM_C5_LDPC_KCL,
        interpretation_tier="algebraic_identity",
        hardware_claim_scope=scope,
        premise_discharge={
            "flip_weight_le_2": {"provenance": "verified", "discharged": len(flips) <= 2, "detail": f"n_flips={len(flips)}"},
            "exact_one_round_recovery": {"provenance": "verified", "discharged": exact_recovered, "detail": f"syndrome_weight={sum(syndromes)}"},
        },
        summary={
            "n_vars": n_vars,
            "girth": 6,
            "n_flips": len(flips),
            "syndrome_weight": sum(syndromes),
            "exact_recovered": exact_recovered,
            "is_even_stopping_set": is_even_stopping_set,
            "failure_mode": failure_mode,
        },
        measurement_available=True,
        measured_conclusion_holds=holds,
    )
    return {
        "n_vars": n_vars,
        "girth": 6,
        "corrupted_bits": sorted(flips),
        "syndrome_weight": sum(syndromes),
        "decoded_bits": decoded,
        "exact_recovered": exact_recovered,
        "is_even_stopping_set": is_even_stopping_set,
        "failure_mode": failure_mode,
        "holds": holds,
        "theorem_applicability": receipt["theorem_applicability"],
        "receipt": receipt,
    }


def _build_ag23_lines() -> tuple[tuple[int, int, int], ...]:
    """Construct all 12 lines of the affine plane AG(2, 3) over F_3^2 (9 points, 3 pts/line, overlap <= 1)."""
    def pt(x: int, y: int) -> int:
        return 3 * x + y

    lines: list[tuple[int, int, int]] = []
    # Vertical lines x = c
    for c in range(3):
        lines.append(tuple(sorted((pt(c, 0), pt(c, 1), pt(c, 2)))))
    # Non-vertical lines y = m*x + b mod 3
    for m in range(3):
        for b in range(3):
            lines.append(tuple(sorted((pt(0, b), pt(1, (m + b) % 3), pt(2, (2 * m + b) % 3)))))
    return tuple(lines)


AG23_LINES: tuple[tuple[int, int, int], ...] = _build_ag23_lines()


def certify_ag23_compressed_sensing(
    support_indices: Sequence[int],
    *,
    amplitudes: Sequence[Any] | None = None,
    tau: Any = Fraction(1, 8),
    m_cs: int = 8,
) -> dict[str, Any]:
    """Certify `AG(2,3)` (`9` sensors, `12` Order-3 atoms, `mu = 1/3`) 2-sparse zero-ghost CS (`R67`).

    Detects and refutes:
      - Sub-threshold amplitudes quenched below `tau` (`sub_threshold_amplitude_quenched_by_deadzone`);
      - `>= 3`-sparse supports inducing false ghost line activations (`ghost_support_exceeds_order3_2sparse_bound`).
    """
    t_q = require_nonneg_fraction(tau, "tau")
    algo_check(t_q < Fraction(1), "CS-TAU", f"tau={t_q} must lie in [0, 1)")
    mc = require_int_strict(m_cs, "m_cs", min_val=1, max_val=64)

    supp_list: list[int] = []
    seen_s: set[int] = set()
    for idx, k in enumerate(support_indices):
        ki = require_int_strict(k, f"support_indices[{idx}]", min_val=0, max_val=len(AG23_LINES) - 1)
        algo_check(ki not in seen_s, "CS-DUP-ATOM", f"Duplicate support atom {ki}")
        seen_s.add(ki)
        supp_list.append(ki)

    if amplitudes is None:
        amps = [Fraction(3, 4)] * len(supp_list)
    else:
        algo_check(len(amplitudes) == len(supp_list), "CS-AMP-LEN", "amplitudes length must equal support_indices length")
        amps = [require_nonneg_fraction(a, f"amplitudes[{i}]") for i, a in enumerate(amplitudes)]

    # Verify pairwise overlap <= 1 and mutual coherence mu = 1/3
    max_overlap = 0
    for i in range(len(AG23_LINES)):
        si = set(AG23_LINES[i])
        for j in range(i + 1, len(AG23_LINES)):
            ov = len(si & set(AG23_LINES[j]))
            if ov > max_overlap:
                max_overlap = ov
    mu_exact = Fraction(max_overlap, 3)

    # Sensor observations y_p = sum_{k in S: p in line_k} amp_k
    y_sensor = [Fraction(0)] * 9
    for k, a in zip(supp_list, amps, strict=True):
        for p in AG23_LINES[k]:
            y_sensor[p] += a

    # Order-3 coincidence detector per atom k: prod_{p in line_k} y_p
    det_out: list[Fraction] = []
    for line in AG23_LINES:
        prod = y_sensor[line[0]] * y_sensor[line[1]] * y_sensor[line[2]]
        num = G_EXACT * Fraction(mc) * prod
        den = GL_EXACT + num
        val = num / den
        det_out.append((val - t_q) if val > t_q else Fraction(0))

    detected = [k for k in range(len(AG23_LINES)) if det_out[k] > 0]
    true_sorted = sorted(supp_list)
    ghosts = sorted(set(detected) - set(true_sorted))
    missed = sorted(set(true_sorted) - set(detected))
    exact_support_recovered = (detected == true_sorted)
    donoho_elad_unique = (len(supp_list) == 0) or ((Fraction(len(supp_list) - 1) * mu_exact) < Fraction(1))

    failure_mode = None
    if ghosts:
        failure_mode = "ghost_support_exceeds_order3_2sparse_bound"
    elif missed:
        failure_mode = "sub_threshold_amplitude_quenched_by_deadzone"

    holds = bool(len(supp_list) <= 2 and exact_support_recovered and len(ghosts) == 0 and len(missed) == 0)
    scope = build_hardware_claim_scope(
        LEVEL_2_EXECUTABLE_SIM,
        model_assumptions=("affine_plane_AG23_overlap_le_1", "order3_coincidence_compressed_sensing"),
    )
    receipt = build_algorithms_semantic_c14_v3_receipt(
        callable_name="certify_ag23_compressed_sensing",
        theorem_fqn=THEOREM_CS_2SPARSE,
        interpretation_tier="algebraic_identity",
        hardware_claim_scope=scope,
        premise_discharge={
            "sparsity_le_2": {"provenance": "verified", "discharged": len(supp_list) <= 2, "detail": f"|S|={len(supp_list)}"},
            "pairwise_overlap_le_1": {"provenance": "verified", "discharged": max_overlap <= 1, "detail": f"mu={mu_exact}"},
            "zero_ghost_and_zero_miss": {"provenance": "verified", "discharged": exact_support_recovered, "detail": f"ghosts={ghosts}, missed={missed}"},
        },
        summary={
            "n_sensors": 9,
            "n_atoms": 12,
            "mutual_coherence_exact": str(mu_exact),
            "true_support": true_sorted,
            "detected_support": detected,
            "ghost_atoms": ghosts,
            "missed_atoms": missed,
            "donoho_elad_coherence_holds": donoho_elad_unique,
            "exact_support_recovered": exact_support_recovered,
            "failure_mode": failure_mode,
        },
        measurement_available=True,
        measured_conclusion_holds=holds,
    )
    return {
        "n_sensors": 9,
        "n_atoms": 12,
        "mutual_coherence_exact": str(mu_exact),
        "true_support": true_sorted,
        "detected_support": detected,
        "ghost_atoms": ghosts,
        "missed_atoms": missed,
        "donoho_elad_coherence_holds": donoho_elad_unique,
        "exact_support_recovered": exact_support_recovered,
        "failure_mode": failure_mode,
        "holds": holds,
        "theorem_applicability": receipt["theorem_applicability"],
        "receipt": receipt,
    }


def certify_passive_kirchhoff_crossbar(
    incoming: Sequence[Sequence[CircuitTerm]],
    *,
    z: Sequence[Any] | None = None,
    u: Sequence[Any] | None = None,
    mismatch_eps: Any = Fraction(1, 10),
) -> dict[str, Any]:
    """Certify exact passive two-rail Kirchhoff conductance divider equivalence & Thomson Joule heat (`R36`).

    Strictly Level-1/3 scoped (`physical_bench_measured = False`). Refutes negative-edge or
    negative-input circuits (proving signed standing burn vs. passive two-rail realizability).
    """
    n = len(incoming)
    algo_check(n >= 1, "KCL-EMPTY", "incoming hypergraph cannot be empty")
    z_vec = [Fraction(0)] * n if z is None else [require_nonneg_fraction(x, f"z[{i}]") for i, x in enumerate(z)]
    u_vec = [Fraction(0)] * n if u is None else [require_exact_fraction(x, f"u[{i}]") for i, x in enumerate(u)]
    algo_check(len(z_vec) == n and len(u_vec) == n, "KCL-LEN", "z and u lengths must equal len(incoming)")
    eps = require_nonneg_fraction(mismatch_eps, "mismatch_eps")
    algo_check(eps < Fraction(1), "KCL-EPS", f"mismatch_eps={eps} must be < 1")

    neg_edges: list[dict[str, Any]] = []
    for i, row in enumerate(incoming):
        for t in row:
            algo_check(isinstance(t, CircuitTerm), "KCL-TERM-TYPE", f"incoming[{i}] must contain CircuitTerm")
            for f_idx in t.factors:
                algo_check(0 <= f_idx < n, "KCL-FACTOR-OOB", f"Factor index {f_idx} out of range 0..{n-1}")
            if t.sign < 0:
                neg_edges.append({"node": i, "mult": t.mult, "factors": list(t.factors)})

    passive_2rail = (len(neg_edges) == 0) and all(ui >= 0 for ui in u_vec)
    total_joule = Fraction(0)
    max_kcl_res = Fraction(0)
    max_joule_id_res = Fraction(0)
    for i, row in enumerate(incoming):
        g_pos = max(Fraction(0), u_vec[i])
        g_neg = max(Fraction(0), -u_vec[i])
        g_gnd = GL_EXACT
        s_sum = Fraction(0)
        d_sum = Fraction(0)
        for t in row:
            prod = Fraction(1)
            for j in t.factors:
                prod *= z_vec[j]
            s_sum += Fraction(t.sign * t.mult) * prod
            d_sum += Fraction(t.mult) * abs(prod)
            g_branch = G_EXACT * Fraction(t.mult) * abs(prod)
            if t.sign > 0:
                g_pos += g_branch
            elif t.sign == 0:
                g_gnd += g_branch
            else:
                g_neg += g_branch

        targ = (u_vec[i] + G_EXACT * s_sum) / (GL_EXACT + abs(u_vec[i]) + G_EXACT * d_sum)
        if passive_2rail:
            v_i = g_pos / (g_pos + g_gnd)
            max_kcl_res = max(max_kcl_res, abs(v_i - targ))
            p_closed = v_i * (Fraction(1) - v_i) * (g_pos + g_gnd)
            p_branch = ((Fraction(1) - v_i) ** 2) * g_pos + (v_i ** 2) * g_gnd
            max_joule_id_res = max(max_joule_id_res, abs(p_closed - p_branch))
            total_joule += p_closed
        else:
            g_tot = g_pos + g_gnd + g_neg
            v_3 = (g_pos - g_neg) / g_tot
            total_joule += ((Fraction(1) - v_3) ** 2) * g_pos + (v_3 ** 2) * g_gnd + ((Fraction(1) + v_3) ** 2) * g_neg

    mismatch_ceiling = eps / (Fraction(2) * (Fraction(1) - eps))
    quiescent_zero = passive_2rail and (total_joule == 0)
    holds = bool(passive_2rail and max_kcl_res == 0 and max_joule_id_res == 0)

    scope = build_hardware_claim_scope(
        LEVEL_1_IDEALIZED_MATH if quiescent_zero else LEVEL_3_BEHAVIORAL_RTL,
        quiescent_zero_power_reported=quiescent_zero,
        model_assumptions=(
            "passive_two_rail_kirchhoff_conductance_divider",
            "idealized_zero_off_conductance_G_off_eq_0",
            "no_physical_bench_wattage_claimed",
        ),
    )
    receipt = build_algorithms_semantic_c14_v3_receipt(
        callable_name="certify_passive_kirchhoff_crossbar",
        theorem_fqn=THEOREM_C5_LDPC_KCL,
        interpretation_tier="algebraic_identity",
        hardware_claim_scope=scope,
        premise_discharge={
            "nonnegative_edges_and_inputs": {"provenance": "verified", "discharged": passive_2rail, "detail": f"neg_edges={len(neg_edges)}"},
            "exact_kcl_equivalence": {"provenance": "verified", "discharged": max_kcl_res == 0, "detail": f"max_kcl_res={max_kcl_res}"},
            "exact_thomson_joule_identity": {"provenance": "verified", "discharged": max_joule_id_res == 0, "detail": f"total_joule={total_joule}"},
        },
        summary={
            "passive_2rail_realizable": passive_2rail,
            "negative_edge_count": len(neg_edges),
            "max_kcl_residual_exact": str(max_kcl_res),
            "max_joule_identity_residual_exact": str(max_joule_id_res),
            "idealized_total_joule_watts_exact": str(total_joule),
            "fanin_independent_mismatch_ceiling_exact": str(mismatch_ceiling),
        },
        measurement_available=True,
        measured_conclusion_holds=holds,
        notes="Level-1 idealized passive circuit model (G_off = 0); excludes transistor leakage and bench measurements.",
    )
    return {
        "passive_2rail_realizable": passive_2rail,
        "negative_edges": neg_edges,
        "max_kcl_residual_exact": str(max_kcl_res),
        "max_joule_identity_residual_exact": str(max_joule_id_res),
        "idealized_total_joule_watts_exact": str(total_joule),
        "fanin_independent_mismatch_ceiling_exact": str(mismatch_ceiling),
        "hardware_claim_scope": scope,
        "holds": holds,
        "theorem_applicability": receipt["theorem_applicability"],
        "receipt": receipt,
    }


__all__ = [
    "THEOREM_HAMMING",
    "THEOREM_CS_2SPARSE",
    "THEOREM_CS_COHERENCE_HAMMING",
    "THEOREM_C5_LDPC_KCL",
    "C5_SHANNON_CODE",
    "AG23_LINES",
    "certify_c5_zero_error_capacity",
    "demonstrate_c5_confusable_tie_counterexample",
    "certify_hamming74_ecc",
    "certify_tanner_ldpc_ecc",
    "certify_ag23_compressed_sensing",
    "certify_passive_kirchhoff_crossbar",
]
