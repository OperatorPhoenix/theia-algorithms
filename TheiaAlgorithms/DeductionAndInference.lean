import Theia.Steering.Part12
import Theia.Steering.Part17
import Theia.Steering.Part18

/-!
# TheiaAlgorithms.DeductionAndInference — Horn-SAT, Stratified Datalog & Viterbi Trellis Inference

Unifies Knaster-Tarski Horn-SAT (`R51`), stratified Datalog equijoin/antijoin (`R69`), and
tropical `(max, +)` Viterbi trellis inference (`R72`) together with their non-Horn, unstratified,
and greedy-emission counterexample converses.
-/

set_option autoImplicit false

namespace TheiaAlgorithms.DeductionAndInference

open scoped BigOperators
open Arche.Core
open Theia.Steering.Part12
open Theia.Steering.Part17
open Theia.Steering.Part18

/-- **Cycle 9C.2 (`C9C_02` — `R72` Tropical Viterbi Optimality, `Order-3` Pruning & Myopic Greedy Escape):**
1. 2-step tropical `(max, +)` Viterbi recursion upper-bounds every trajectory and attains an exact
   maximizing path `(s0*, s1*)`;
2. Positive-cone `Order-3` trellis encoding prunes forbidden zero-factor transitions to exact `0.0`
   (zero `log(0) = -∞` NaNs) while firing admissible transitions inside `(0, 1)`;
3. Mutual-shunt column competition strictly preserves higher-support survivor dominance, while
   multi-step Viterbi strictly beats the 1-step myopic greedy emission argmax trap. -/
theorem c9c_02_tropical_viterbi_bellman_trellis_pruning_and_greedy_trap_recovery
    {N : ℕ} (K : ℕ) (pi0 : Fin (K + 1) → ℝ) (A1 A2 : Fin (K + 1) → Fin (K + 1) → ℝ)
    (G : OneLawHypergraph N) (g gL tau e0_hi e0_lo a_trap00 a_trap01 a_good11 e1_0 e1_1 : ℝ)
    (u z : Fin N → ℝ) (dst dst_lo dst_hi : Fin N)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hu_dst : u dst = 0) (hz : ∀ i : Fin N, 0 ≤ z i)
    (hpos : ∀ e ∈ G.incoming dst, e.sign = TermSign.pos ∨ e.sign = TermSign.zero)
    (hu_lo : u dst_lo = 0) (hu_hi : u dst_hi = 0)
    (hS_nn : 0 ≤ G.signedSum z dst_lo)
    (hS_lt : G.signedSum z dst_lo < G.signedSum z dst_hi)
    (hD_le : G.denomSum z dst_hi ≤ G.denomSum z dst_lo)
    (h_greedy0 : e0_lo < e0_hi)
    (htrap0 : a_trap00 + e1_0 ≤ a_trap01 + e1_1)
    (h_gap : e0_hi - e0_lo < a_good11 - a_trap01) :
    ((∀ s0 s1 s2 : Fin (K + 1), pi0 s0 + A1 s0 s1 + A2 s1 s2 ≤ r72_viterbi2 K pi0 A1 A2 s2) ∧
      (∀ s2 : Fin (K + 1), ∃ s0 s1 : Fin (K + 1),
        r72_viterbi1 K pi0 A1 s1 = pi0 s0 + A1 s0 s1 ∧
        r72_viterbi2 K pi0 A1 A2 s2 = pi0 s0 + A1 s0 s1 + A2 s1 s2)) ∧
    (((∀ e ∈ G.incoming dst, e.sign ≠ TermSign.zero → ∃ j ∈ e.factors, z j = 0) →
        ol1Step g gL tau G u z dst = 0) ∧
      (∀ e_win ∈ G.incoming dst, e_win.sign = TermSign.pos →
        tau < (g * (e_win.mult : ℝ) * e_win.evalProd z) / (gL + g * G.denomSum z dst) →
        0 < ol1Step g gL tau G u z dst ∧ ol1Step g gL tau G u z dst < 1)) ∧
    (ol1Target g gL G u z dst_lo < ol1Target g gL G u z dst_hi ∧
      (0 < ol1Step g gL tau G u z dst_hi →
        ol1Step g gL tau G u z dst_lo < ol1Step g gL tau G u z dst_hi) ∧
      max (e0_hi + a_trap00 + e1_0) (e0_hi + a_trap01 + e1_1) < e0_lo + a_good11 + e1_1) := by
  have hvit := r72_tropical_viterbi_two_step_bellman_path_optimality K pi0 A1 A2
  have hprun := r72_positive_cone_order3_trellis_impossible_transition_exact_zero_pruning
    G g gL tau hg hgL htau u z dst hu_dst hz hpos
  have hdom := r72_mutual_shunt_trellis_survivor_strict_dominance
    G g gL tau hg hgL htau u z dst_lo dst_hi hu_lo hu_hi hS_nn hS_lt hD_le
  have htrap := r72_greedy_emission_argmax_trap_vs_viterbi_trellis_recovery
    e0_hi e0_lo a_trap00 a_trap01 a_good11 e1_0 e1_1 h_greedy0 htrap0 h_gap
  exact ⟨hvit, hprun, ⟨hdom.1, hdom.2.2, htrap.2⟩⟩

/-- **Family 03 Capstone — Horn-SAT Minimal-Model Decision & Stratified Datalog vs. Negation Converses:**
Composes `R51` Knaster-Tarski least-model convergence, goal-conflict iff, and non-Horn oscillation
converse with `R69` Datalog transitive-closure soundness/completeness, pure-shunt stratified
anti-join relational difference, and premature unstratified anti-join hazard. -/
theorem ta_horn_sat_and_stratified_datalog_fixed_point_vs_converse
    {N_h V N : ℕ}
    (prog : List (r51_DefiniteHornClause N_h)) (goals : List (List (Fin N_h)))
    (E : Fin V → Fin V → Bool)
    (G : OneLawHypergraph N) (gate_s2 cellP cellR cellQ : Fin N) (m_p m_anti : ℕ)
    (bP bR : Bool) (g gL tau z_g z_hi : ℝ) (u z : Fin N → ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hzg : 0 ≤ z_g) (hzhi : 0 ≤ z_hi)
    (hinc : G.incoming cellQ =
      [⟨TermSign.pos, m_p, [gate_s2, cellP]⟩, ⟨TermSign.zero, m_anti, [gate_s2, cellR]⟩])
    (hu0 : u cellQ = 0)
    (hP : z cellP = if bP then z_hi else 0)
    (hR : z cellR = if bR then z_hi else 0) :
    let M_star := r51_hornIter prog N_h
    (r51_hornStep prog M_star = M_star ∧
      r51_IsHornModel prog M_star ∧
      ((∃ M : Fin N_h → Bool, r51_IsHornModel prog M ∧
          ∀ g_cl ∈ goals, ∃ p ∈ g_cl, M p = false) ↔
        (∀ g_cl ∈ goals, ∃ p ∈ g_cl, M_star p = false))) ∧
    ((∀ (t : ℕ) (x z_v : Fin V),
        r69_datalogIter E t x z_v = true → r69_datalogIter E (t + 1) x z_v = true) ∧
      (∀ (k : ℕ) (path : Fin (k + 2) → Fin V),
        (∀ s : Fin (k + 1), E (path s.castSucc) (path s.succ) = true) →
        r69_datalogIter E (k + 1) (path 0) (path (Fin.last (k + 1))) = true)) ∧
    ((z gate_s2 = 0 → ol1Step g gL tau G u z cellQ = 0) ∧
      (z gate_s2 = z_g →
        tau < (g * (m_p : ℝ) * (z_g * z_hi)) / (gL + g * (m_p : ℝ) * (z_g * z_hi)) →
        (g * (m_p : ℝ) * (z_g * z_hi)) /
            (gL + g * ((m_p : ℝ) * (z_g * z_hi) + (m_anti : ℝ) * (z_g * z_hi))) ≤ tau →
        (0 < ol1Step g gL tau G u z cellQ ↔ (bP = true ∧ bR = false)))) ∧
    ((let g_nh : ℝ := 11 / 32
      let gL_nh : ℝ := 1 / 2
      let tau_nh : ℝ := 1 / 1048576
      let G_nh : OneLawHypergraph 1 := ⟨fun _ => [⟨TermSign.neg, 8, [0]⟩]⟩
      let u_nh : Fin 1 → ℝ := fun _ => 3 / 2
      7 / 10 < ol1Step g_nh gL_nh tau_nh G_nh u_nh (fun _ => 0) 0 ∧
      (∀ z_nh : Fin 1 → ℝ, 7 / 10 ≤ z_nh 0 → ol1Step g_nh gL_nh tau_nh G_nh u_nh z_nh 0 < 0)) ∧
      (let E3 : Fin 3 → Fin 3 → Bool := fun x z_v => decide ((x = 0 ∧ z_v = 1) ∨ (x = 1 ∧ z_v = 2))
       (true && !(r69_datalogIter E3 1 0 2)) = true ∧
       (true && !(r69_datalogIter E3 2 0 2)) = false)) := by
  dsimp only
  have hconv := r51_horn_iter_converges_in_N_steps_to_least_horn_model prog
  have hiff := r51_horn_sat_goal_conflict_decision_iff_on_minimal_model prog goals
  have hdat := r69_datalog_monotone_chain_soundness_and_path_completeness E
  have hanti := r69_stratified_antijoin_pure_shunt_exact_relational_difference
    G gate_s2 cellP cellR cellQ m_p m_anti bP bR g gL tau z_g z_hi u z
    hg hgL htau hzg hzhi hinc hu0 hP hR
  have hnh := r51_non_horn_signed_negation_frustrated_oscillation_converse
  have hunstr := r69_premature_unstratified_antijoin_hazard_and_self_negation_converse
  exact ⟨⟨hconv.1, hconv.2.1, hiff⟩, ⟨hdat.1, hdat.2.2⟩, hanti, ⟨hnh, hunstr.1, hunstr.2.1⟩⟩

end TheiaAlgorithms.DeductionAndInference
