import Theia.Steering.Part14
import Theia.Steering.Part18

/-!
# TheiaAlgorithms.CausalAndControl — Pearl `do(X)` Interventions & QP-Free Control Barrier Shields

Unifies Pearl backdoor bias decomposition, confounded sign-reversal, and surgical pure-shunt
`do(X=0)` severance (`R58`) with QP-free discrete control barrier invariance, closed-form minimal
integer shunt synthesis, zero interior invasiveness, and unshielded breach converses (`R75`).
-/

set_option autoImplicit false

namespace TheiaAlgorithms.CausalAndControl

open scoped BigOperators
open Arche.Core
open Theia.Steering.Part14
open Theia.Steering.Part18

/-- **Family 05 Capstone — Pearl Backdoor Recovery, Confounded Sign Reversal & Surgical `do(X=0)` Clamping:**
Composes `R58` backdoor adjustment bias decomposition and Simpson sign-reversal witness with
surgical pure-shunt `do(X=0)` severance leaving every non-intervened coordinate bit-identically
equal to mutilated-graph evolution. -/
theorem ta_pearl_do_surgery_backdoor_recovery_and_zero_collateral
    {N : ℕ} (m_ux m_uy m_cure m_do : ℕ)
    (g gL tau uY z_u x_hi x_sev : ℝ)
    (G : OneLawHypergraph N) (X do_gate : Fin N) (u : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (huY : 0 < uY) (hmcure : 1 ≤ m_cure) :
    let G_med := r58_confoundedMedGraph m_ux m_uy m_cure
    let u_med : Fin 3 → ℝ := fun i => if i = 2 then uY else 0
    let e_do : OneLawTerm N := ⟨TermSign.zero, m_do, [do_gate]⟩
    let G_do : OneLawHypergraph N :=
      ⟨fun i => if i = X then e_do :: G.incoming i else G.incoming i⟩
    ((∀ {K : ℕ} (p p_cond1 p_cond0 : Fin K → ℝ) (Y : Bool → Fin K → ℝ),
        ((∑ s : Fin K, p_cond1 s * Y true s) - (∑ s : Fin K, p_cond0 s * Y false s)) -
            (∑ s : Fin K, p s * (Y true s - Y false s)) =
          ∑ s : Fin K, ((p_cond1 s - p s) * Y true s - (p_cond0 s - p s) * Y false s)) ∧
      (∀ z_stratum : ℝ, 0 ≤ z_stratum → 0 < x_hi →
        ol1Target g gL (r58_mutilate G_med 1) u_med
            (fun i => if i = 0 then z_stratum else if i = 1 then x_hi else 0) 2 <
          ol1Target g gL (r58_mutilate G_med 1) u_med
            (fun i => if i = 0 then z_stratum else 0) 2) ∧
      (0 < z_u → 0 < x_sev → uY * (m_cure : ℝ) * x_sev < gL * (m_uy : ℝ) * z_u →
        ol1Target g gL G_med u_med (fun _ => 0) 2 <
          ol1Target g gL G_med u_med (fun i => if i = 0 then z_u else if i = 1 then x_sev else 0) 2)) ∧
    ((∀ z : Fin N → ℝ, z do_gate = 0 → ∀ i : Fin N,
        ol1Step g gL tau G_do u z i = ol1Step g gL tau G u z i) ∧
      (∀ (z : Fin N → ℝ) (i : Fin N), i ≠ X →
        ol1Step g gL tau G_do u z i = ol1Step g gL tau (r58_mutilate G X) u z i)) := by
  dsimp only
  have hbd := r58_pearl_backdoor_adjustment_bias_decomposition_and_exact_recovery
  have hrev := r58_confounded_backdoor_sign_reversal_vs_true_do_causal_effect
    m_ux m_uy m_cure g gL uY z_u x_hi x_sev hg hgL huY hmcure
  have hsurg := r58_surgical_pure_shunt_do_zero_severance_and_zero_collateral
    G X do_gate m_do g gL tau u
  exact ⟨⟨hbd.1, hrev.1, hrev.2⟩, ⟨hsurg.1, hsurg.2.1⟩⟩

/-- **Family 06 Capstone — QP-Free Control Safety Barrier Invariance, Minimal Shunt Synthesis & Unshielded Breach Converse:**
Composes `R75` discrete CBF all-time forward safety invariance, closed-form minimal integer
pure-shunt synthesis iff, exact zero interior invasiveness when the hazard shield is quiescent,
and the finite-step unshielded nominal breach converse. -/
theorem ta_qp_free_cbf_invariance_and_unshielded_breach_converse
    {X U : Type} {N : ℕ}
    (f : X → U → X) (k : X → U) (h : X → ℝ) (alpha : ℝ) (x0 : X)
    (g gL tau S_max z_haz v_safe d x_start x_obs v_min : ℝ)
    (v_seq : ℕ → ℝ) (K_steps : ℕ)
    (G_nom : OneLawHypergraph N) (shields : List (Fin N × OneLawTerm N))
    (u z : Fin N → ℝ)
    (ha0 : 0 < alpha) (ha1 : alpha ≤ 1)
    (hcbf : ∀ x : X, 0 ≤ h x → h (f x (k x)) - h x ≥ -alpha * h x)
    (hsafe0 : 0 ≤ h x0)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hS : 0 < S_max) (hz : 0 < z_haz) (hv : 0 < v_safe) (hd : 0 ≤ d)
    (hzero_sign : ∀ p ∈ shields, p.2.sign = TermSign.zero)
    (hquiescent : ∀ p ∈ shields, ∃ j ∈ p.2.factors, z j = 0)
    (hv_lb : ∀ t : ℕ, v_min ≤ v_seq t)
    (hbreach : x_obs - x_start < (K_steps : ℝ) * v_min) :
    (∀ t : ℕ,
      (1 - alpha) ^ t * h x0 ≤ h (r75_cbfIter f k x0 t) ∧
      0 ≤ h (r75_cbfIter f k x0 t)) ∧
    (shrinkTau tau ((g * S_max) / (gL + g * (S_max + d * z_haz))) ≤ v_safe ↔
      (g * S_max * (1 - (v_safe + tau)) - gL * (v_safe + tau)) /
        (g * z_haz * (v_safe + tau)) ≤ d) ∧
    (∀ i : Fin N,
      ol1Step g gL tau (G_nom.addBroadcastEdges shields) u z i = ol1Step g gL tau G_nom u z i) ∧
    (x_obs - (x_start + ((Finset.range K_steps).sum v_seq)) < 0) := by
  have hinv := r75_discrete_cbf_all_time_forward_safety_invariance_and_exponential_margin
    f k h alpha x0 ha0 ha1 hcbf hsafe0
  have hsyn := r75_closed_form_minimal_integer_cbf_shunt_synthesis_iff
    g gL tau S_max z_haz v_safe d hg hgL htau hS hz hv hd
  have hzero := r75_pure_shunt_cbf_shield_exact_zero_interior_invasiveness
    G_nom shields g gL tau u z hzero_sign hquiescent
  have hbr := r75_unshielded_nominal_controller_finite_step_barrier_breach_converse
    x_start x_obs v_min v_seq K_steps hv_lb hbreach
  exact ⟨hinv, hsyn, fun i => (hzero i).2.2, hbr⟩

end TheiaAlgorithms.CausalAndControl
