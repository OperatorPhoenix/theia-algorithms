import Theia.Steering.Part09
import Theia.Steering.Part11
import Theia.Steering.Part15
import Theia.Steering.Part16

/-!
# TheiaAlgorithms.CodingSensingAndKirchhoff — Zero-Error `C_5`, Hamming/LDPC, `AG(2,3)` Compressed Sensing & Passive Kirchhoff Crossbars

Unifies canonical `Reflux` Hamming `[7,4,3]` and compressed-sensing laws (`C10A_04`, `C10A_05`,
`C10A_07`) with `R63` Shannon pentagon `C_5` zero-error capacity, `R64` girth-6 Tanner LDPC, and
`R36` passive two-rail Kirchhoff divider equivalence vs. signed negative-edge impossibility.

**Level 1 Hardware Scoping Notice:** Passive Kirchhoff zero-dark-power identities hold strictly at
Level 1 under idealized zero off-conductance (`G_off = 0`, `G_pos = 0`).
-/

set_option autoImplicit false

namespace TheiaAlgorithms.CodingSensingAndKirchhoff

open scoped BigOperators
open Arche.Core
open Theia.Steering.Part09
open Theia.Steering.Part11
open Theia.Steering.Part15
open Theia.Steering.Part16

/-- **Cycle 10A.4 (`C10A_04` — `R44` Hamming `[7,4,3]` Positive-Cone ECC, Clean Invariance & `4/7` Rate Advantage):**
1. Pure-excitatory dual-rail `XOR` encodes exact parity, and Order-3 3-syndrome intersection
   activates uniquely 1 of 7 error locators on every nonzero syndrome (all `0` when clean);
2. On `OneLawHypergraph`, clean codewords (`z errLoc = 0`) suffer exact `0.0` flip disturbance,
   and all `128/128` zero- & single-bit corrupted Hamming `[7,4,3]` codewords self-heal identically;
3. Post-correction block failure obeys `P_fail ≤ 21 * p^2 < p` on `(0, 1/21)` at rate `4/7 > 1/3`. -/
theorem c10a_04_hamming74_order3_syndrome_intersection_clean_zero_disturb_and_rate_advantage
    {N : ℕ} (G_pass : OneLawHypergraph N) (flipEdges : List (OneLawTerm N))
    (m zhi g gL tau p : ℝ) (a b s1 s2 s3 b0 b1 b2 b3 : Bool)
    (err i_bit : Fin 7) (u z : Fin N → ℝ) (out errLoc : Fin N)
    (hm : 0 < m) (hzhi : 0 < zhi)
    (hgated : ∀ e ∈ flipEdges, errLoc ∈ e.factors) (hclean : z errLoc = 0)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let A0 := if a then (0 : ℝ) else zhi
    let A1 := if a then zhi else (0 : ℝ)
    let B0 := if b then (0 : ℝ) else zhi
    let B1 := if b then zhi else (0 : ℝ)
    let X0 := m * (A0 * B0 + A1 * B1)
    let X1 := m * (A0 * B1 + A1 * B0)
    let S1_0 := if s1 then (0 : ℝ) else zhi
    let S1_1 := if s1 then zhi else (0 : ℝ)
    let S2_0 := if s2 then (0 : ℝ) else zhi
    let S2_1 := if s2 then zhi else (0 : ℝ)
    let S3_0 := if s3 then (0 : ℝ) else zhi
    let S3_1 := if s3 then zhi else (0 : ℝ)
    let clean := m * S1_0 * S2_0 * S3_0
    let loc : Fin 7 → ℝ := fun i =>
      let f1 := if (i.1 + 1) % 2 == 1 then S1_1 else S1_0
      let f2 := if ((i.1 + 1) / 2) % 2 == 1 then S2_1 else S2_0
      let f3 := if ((i.1 + 1) / 4) % 2 == 1 then S3_1 else S3_0
      m * f1 * f2 * f3
    let G_ecc : OneLawHypergraph N :=
      ⟨fun k => if k = out then flipEdges ++ G_pass.incoming out else G_pass.incoming k⟩
    let msg : Fin 4 → Bool := fun k =>
      match k.1 with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3
    let cw := hamming74Encode msg
    let corrupted : Fin 7 → Bool := fun j => if j = err then !cw j else cw j
    let P_fail := 1 - (1 - p) ^ 7 - 7 * p * (1 - p) ^ 6
    (((0 < X1 ∧ X0 = 0) ↔ xor a b = true) ∧
      (((s1 = false ∧ s2 = false ∧ s3 = false) → 0 < clean ∧ ∀ j : Fin 7, loc j = 0) ∧
        (¬ (s1 = false ∧ s2 = false ∧ s3 = false) →
          clean = 0 ∧ ∃ j : Fin 7, 0 < loc j ∧ ∀ l : Fin 7, l ≠ j → loc l = 0))) ∧
    (ol1Step g gL tau G_ecc u z out = ol1Step g gL tau G_pass u z out ∧
      hamming74Syndrome cw = (false, false, false) ∧
      hamming74Correct corrupted i_bit = cw i_bit) ∧
    ((1 / 3 : ℝ) < 4 / 7 ∧ P_fail ≤ 21 * p ^ 2 ∧ (0 < p → p < 1 / 21 → P_fail < p)) := by
  have hxor := (r44_dual_rail_positive_cone_xor_zero_spacer_and_exact_parity m zhi a b hm hzhi).2.2.1
  have hloc := r44_order3_three_syndrome_intersection_unique_onehot_locator m zhi s1 s2 s3 hm hzhi
  have hcl := r44_clean_codeword_zero_flip_disturbance_on_hypergraph
    G_pass flipEdges g gL tau u z out errLoc hgated hclean
  have h128 := r44_hamming74_exhaustive_128_single_error_exact_recovery b0 b1 b2 b3 err i_bit
  have hrate := r44_hamming74_quadratic_block_error_bound_and_rate_advantage p hp0 hp1
  exact ⟨⟨hxor, hloc⟩, ⟨hcl, h128.1, h128.2.2⟩, ⟨hrate.1, hrate.2.2.1, hrate.2.2.2⟩⟩

/-- **Cycle 10A.5 (`C10A_05` — `R67_01–02` Order-3 2-Sparse Zero-Ghost Support & Explaining-Away Deadzone):**
1. Overlap-`≤ 1` Order-3 compressed-sensing detectors recover every `≤ 2`-sparse support with exact
   `0` ghost false activations;
2. Divisive explaining-away competitor shunting widens the `shrinkTau` ghost-suppression deadzone
   with exact `iff` threshold `(tau / (1 - tau)) * (gL + g * m_ea * z win)`. -/
theorem c10a_05_order3_2sparse_zero_ghost_and_explaining_away_deadzone
    {D N : ℕ} (G G_ea : OneLawHypergraph N)
    (p1 p2 p3 out : Fin D → Fin N) (S : Finset (Fin D))
    (m_cs m_leak m_ea : ℕ) (g gL tau y_min : ℝ)
    (u z u_ea z_ea : Fin N → ℝ) (corr win ghost : Fin N)
    (hg : 0 < g) (hgL : 0 < gL) (htau0 : 0 < tau) (htau1 : tau < 1) (hymin : 0 < y_min)
    (hdistinct : ∀ k : Fin D, p1 k ≠ p2 k ∧ p1 k ≠ p3 k ∧ p2 k ≠ p3 k)
    (hoverlap : ∀ k j : Fin D, k ≠ j → ∀ a b : Fin N, a ≠ b →
      (a = p1 k ∨ a = p2 k ∨ a = p3 k) → (b = p1 k ∨ b = p2 k ∨ b = p3 k) →
      (a = p1 j ∨ a = p2 j ∨ a = p3 j) → (b = p1 j ∨ b = p2 j ∨ b = p3 j) → False)
    (hS_le2 : S.card ≤ 2)
    (hinc : ∀ k : Fin D, G.incoming (out k) = [⟨TermSign.pos, m_cs, [p1 k, p2 k, p3 k]⟩])
    (hu : ∀ k : Fin D, u (out k) = 0)
    (hz_zero : ∀ p : Fin N, (∀ j ∈ S, p ≠ p1 j ∧ p ≠ p2 j ∧ p ≠ p3 j) → z p = 0)
    (hz_act : ∀ j ∈ S, y_min ≤ z (p1 j) ∧ y_min ≤ z (p2 j) ∧ y_min ≤ z (p3 j))
    (hign : tau < (g * (m_cs : ℝ) * y_min ^ 3) / (gL + g * (m_cs : ℝ) * y_min ^ 3))
    (hu_ea : u_ea ghost = 0)
    (hinc_ea : G_ea.incoming ghost = [⟨TermSign.pos, m_leak, [corr]⟩, ⟨TermSign.zero, m_ea, [win]⟩])
    (hcorr : 0 ≤ z_ea corr) (hwin : 0 ≤ z_ea win) :
    ((∀ k : Fin D, k ∉ S → ol1Step g gL tau G u z (out k) = 0) ∧
      (∀ j ∈ S, 0 < ol1Step g gL tau G u z (out j))) ∧
    ((ol1Step g gL tau G_ea u_ea z_ea ghost = 0 ↔
        g * (m_leak : ℝ) * z_ea corr ≤ (tau / (1 - tau)) * (gL + g * (m_ea : ℝ) * z_ea win)) ∧
      (1 ≤ m_ea → 0 < z_ea win →
        (tau / (1 - tau)) * gL < (tau / (1 - tau)) * (gL + g * (m_ea : ℝ) * z_ea win))) := by
  have hcard3 : ∀ k : Fin D, ({p1 k, p2 k, p3 k} : Finset (Fin N)).card = 3 := by
    intro k
    rcases hdistinct k with ⟨h12, h13, h23⟩
    simp [Finset.card_insert_of_notMem, h12, h13, h23]
  have hov : ∀ k j : Fin D, k ≠ j →
      (({p1 k, p2 k, p3 k} : Finset (Fin N)) ∩ {p1 j, p2 j, p3 j}).card ≤ 1 := by
    intro k j hkj
    by_contra hgt
    rcases Finset.one_lt_card.mp (Nat.lt_of_not_ge hgt) with ⟨a, ha, b, hb, hab⟩
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at ha hb
    exact hoverlap k j hkj a b hab ha.1 hb.1 ha.2 hb.2
  have hzz : ∀ p : Fin N, (∀ j ∈ S, p ∉ ({p1 j, p2 j, p3 j} : Finset (Fin N))) → z p = 0 := by
    intro p hp
    refine hz_zero p (fun j hj => ?_)
    have h := hp j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    exact ⟨h.1, h.2.1, h.2.2⟩
  have hza : ∀ j ∈ S, ∀ p ∈ ({p1 j, p2 j, p3 j} : Finset (Fin N)), y_min ≤ z p := by
    intro j hj p hp
    rcases hz_act j hj with ⟨h1, h2, h3⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  exact ⟨r67_order3_low_overlap_compressed_sensing_exact_2sparse_zero_ghost_support
      G p1 p2 p3 out S m_cs g gL tau y_min u z hg hgL htau0.le hymin
      hcard3 hov hS_le2 hinc hu hzz hza hign,
    r67_divisive_explaining_away_shunt_widens_ghost_suppression_deadzone_iff
      G_ea m_leak m_ea g gL tau u_ea z_ea corr win ghost hg hgL htau0 htau1 hu_ea hinc_ea hcorr hwin⟩

/-- **Cycle 10A.7 (`C10A_07` — `R67_03` Donoho–Elad Exact Sparse Uniqueness × `R44_05` Hamming Two-Bit Aliasing Converse):**
1. Unit-column mutual coherence `((K_supp : ℝ) - 1) * mu < 1` forces exact compressed-sensing
   uniqueness `x1 = x2` for any two vectors differing on at most `K_supp` coordinates;
2. Conversely, exceeding the Hamming `[7,4,3]` minimum-distance-3 single-error capacity with any
   distinct two-bit flip `e1 ≠ e2` produces a nonzero aliased syndrome and guaranteed miscorrection
   onto a distinct codeword (`∃ k, hamming74Correct rx2 k ≠ cw k`). -/
theorem c10a_07_donoho_elad_coherence_uniqueness_and_hamming_two_bit_aliasing_converse
    {D P : ℕ} (K_supp : ℕ) (mu : ℝ) (Phi : Fin P → Fin D → ℝ) (x1 x2 : Fin D → ℝ)
    (b0 b1 b2 b3 : Bool) (e1 e2 : Fin 7)
    (hunit : ∀ j : Fin D, ∑ p : Fin P, (Phi p j) ^ 2 = 1)
    (hmu_nn : 0 ≤ mu)
    (hcoh : ∀ j k : Fin D, j ≠ k → |∑ p : Fin P, Phi p j * Phi p k| ≤ mu)
    (hK1 : 1 ≤ K_supp) (hinc_mu : ((K_supp : ℝ) - 1) * mu < 1)
    (hmeas : ∀ p : Fin P, ∑ j : Fin D, Phi p j * x1 j = ∑ j : Fin D, Phi p j * x2 j)
    (hsupp : (Finset.univ.filter fun j : Fin D => x1 j ≠ x2 j).card ≤ K_supp)
    (hne : e1 ≠ e2) :
    let msg : Fin 4 → Bool := fun k =>
      match k.1 with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3
    let cw := hamming74Encode msg
    let rx2 : Fin 7 → Bool := fun j => if j = e1 ∨ j = e2 then !cw j else cw j
    x1 = x2 ∧
    hamming74Syndrome rx2 ≠ (false, false, false) ∧
    ∃ k : Fin 7, hamming74Correct rx2 k ≠ cw k := by
  have huniq := r67_mutual_coherence_sparse_compressed_sensing_exact_uniqueness
    Phi mu K_supp x1 x2 hunit hmu_nn hcoh hK1 hinc_mu hmeas hsupp
  have halias := r44_hamming74_two_bit_error_syndrome_aliasing_converse b0 b1 b2 b3 e1 e2 hne
  exact ⟨huniq, halias.1, halias.2⟩

/-- **Family 10 Capstone — `C_5` Zero-Error Capacity, Tanner LDPC Stopping-Set Wall & Passive Kirchhoff Divider:**
Composes `R63` Shannon pentagon 5-codeword zero-error uniqueness and confusable-pair tie converse
with `R64` Tanner clean-codeword zero-flip invariance and even stopping-set trapping converse and
`R36` passive two-rail Kirchhoff KCL equivalence vs. signed negative-edge impossibility. -/
theorem ta_c5_zero_error_tanner_ldpc_and_passive_kirchhoff_divider
    {M N_var N : ℕ}
    (G_c5 G_ldpc G_kcl G_neg : OneLawHypergraph N)
    (varsOf : Fin M → Finset (Fin N_var)) (cw : Fin N_var → Bool) (S_stop : Finset (Fin N_var))
    (synNode : Fin M → Fin N) (checks_v : Finset (Fin M))
    (m_c5 m_r : ℕ) (g gL tau : ℝ)
    (u_c5 z_c5 u_l z_l u_k z_k u_n z_n : Fin N → ℝ)
    (dec1 dec2 rx_a rx_b rx_shared vFalse vTrue holdNode flipNode outFalse i_k i_n : Fin N)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hu_c5 : u_c5 dec1 = u_c5 dec2)
    (hinc1 : G_c5.incoming dec1 = [⟨TermSign.pos, m_c5, [rx_a]⟩, ⟨TermSign.pos, m_c5, [rx_shared]⟩])
    (hinc2 : G_c5.incoming dec2 = [⟨TermSign.pos, m_c5, [rx_b]⟩, ⟨TermSign.pos, m_c5, [rx_shared]⟩])
    (ha0 : z_c5 rx_a = 0) (hb0 : z_c5 rx_b = 0)
    (hu_flip : u_l flipNode = 0) (hu_out : u_l outFalse = 0)
    (hcw : ∀ c ∈ checks_v, ((varsOf c).filter fun v => cw v = true).card % 2 = 0)
    (hsyn : ∀ c ∈ checks_v, ((varsOf c).filter fun v => cw v = true).card % 2 = 0 → z_l (synNode c) = 0)
    (hquorum : ∀ e ∈ G_ldpc.incoming flipNode, e.sign ≠ TermSign.zero → ∃ c ∈ checks_v, synNode c ∈ e.factors)
    (hout_inc : G_ldpc.incoming outFalse = [⟨.pos, m_r, [vFalse, holdNode]⟩, ⟨.pos, m_r, [vTrue, flipNode]⟩])
    (hz_vFalse : z_l vFalse = 0) (hz_flip : z_l flipNode = 0)
    (hstop_ne : S_stop.Nonempty)
    (hstop_even : ∀ c : Fin M, (varsOf c ∩ S_stop).card % 2 = 0)
    (hu_k : 0 ≤ u_k i_k) (hz_k : ∀ j : Fin N, 0 ≤ z_k j)
    (hpos_k : ∀ e ∈ G_kcl.incoming i_k, e.sign ≠ TermSign.neg)
    (hneg_n : u_n i_n + g * G_neg.signedSum z_n i_n < 0) :
    ((∀ c1 c2 y1 y2 : Fin 5,
        (r63_pentagonPossible (r63_shannonPentagon5 c1).1 y1 &&
         r63_pentagonPossible (r63_shannonPentagon5 c1).2 y2) = true →
        (r63_pentagonPossible (r63_shannonPentagon5 c2).1 y1 &&
         r63_pentagonPossible (r63_shannonPentagon5 c2).2 y2) = true →
        c1 = c2) ∧
      ol1Step g gL tau G_c5 u_c5 z_c5 dec1 = ol1Step g gL tau G_c5 u_c5 z_c5 dec2) ∧
    (ol1Step g gL tau G_ldpc u_l z_l flipNode = 0 ∧
      ol1Step g gL tau G_ldpc u_l z_l outFalse = 0 ∧
      (Finset.univ.filter fun c : Fin M => (varsOf c ∩ S_stop).card % 2 = 1).card = 0) ∧
    ((∀ V : ℝ, kirchhoffPosCond g G_kcl u_k z_k i_k * (1 - V) -
          kirchhoffGndCond g gL G_kcl z_k i_k * V = 0 ↔ V = ol1Target g gL G_kcl u_k z_k i_k) ∧
      ol1Target g gL G_neg u_n z_n i_n < 0) := by
  have hc5 := r63_pentagon_c5_lovasz_two_symbol_supermultiplicative_five_code
  have htie := r63_confusable_codewords_ambiguous_output_tie_converse_on_hypergraph
    G_c5 g gL tau dec1 dec2 rx_a rx_b rx_shared m_c5 u_c5 z_c5 hu_c5 hinc1 hinc2 ha0 hb0
  have hcl := r64_tanner_clean_codeword_zero_flip_trigger_on_hypergraph
    G_ldpc varsOf cw synNode checks_v m_r g gL tau htau u_l z_l
    vFalse vTrue holdNode flipNode outFalse hu_flip hu_out hcw hsyn hquorum hout_inc hz_vFalse hz_flip
  have hst := r64_even_intersection_stopping_set_zero_syndrome_trapping_converse
    varsOf S_stop hstop_ne hstop_even
  have hkcl := r36_passive_kirchhoff_divider_exact_ol1Target_equivalence
    G_kcl g gL hg hgL u_k z_k i_k hu_k hz_k hpos_k
  have hneg := r36_signed_negative_edge_passive_kirchhoff_impossibility
    G_neg g gL hg hgL u_n z_n i_n hneg_n
  exact ⟨⟨hc5.2.1, htie.2⟩, ⟨hcl.2.1, hcl.2.2, hst.2⟩, ⟨hkcl.2.2.2.2, hneg.1⟩⟩

end TheiaAlgorithms.CodingSensingAndKirchhoff
