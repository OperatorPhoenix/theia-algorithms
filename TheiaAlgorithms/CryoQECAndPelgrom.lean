import Arche.Seeds.MasterSeedLaws
import Theia.Steering.Part09
import Theia.Steering.Part17
import Theia.Steering.Part21

/-!
# TheiaAlgorithms.CryoQECAndPelgrom — Cryogenic QEC (`d=3, d=5`) & Pelgrom Analog Self-Calibration

Unifies canonical `Reflux` `d=3` toric stabilizer (`C9C_01`) and `R80` Pelgrom ratiometric
mismatch self-calibration (`C8C_03`) with `R82` `d=5` cluster-growth QEC.

**Level 1 Hardware Scoping Notice:** All quiescent zero-watt (`= 0`) identities proven in this module
apply strictly at Level 1 (the idealized two-rail passive conductance divider model with zero
off-conductance `G_off = 0` and clean quiescent inputs `G_pos = 0`). No physical cryo-cooler,
CMOS subthreshold leakage, or bench measurement claim is made.
-/

set_option autoImplicit false

namespace TheiaAlgorithms.CryoQECAndPelgrom

open scoped BigOperators
open Arche.Core
open Arche.Seeds.MasterSeedLaws
open Theia.Steering.Part09
open Theia.Steering.Part17
open Theia.Steering.Part21

/-- **Cycle 9C.1 (`C9C_01` — `R68` `0.0 W` Cryogenic `XOR4` Stabilizer, Toric `∂₁ ∘ ∂₂ = 0` & `54`-Pauli Injectivity):**
1. Pure positive-cone `XOR4` stabilizer node `syn` rests at exact `0` on clean cycles and fires
   `> 0` iff odd 4-qubit parity (`16/16` truth table);
2. Across any quiescent `CryoBank`, summed two-rail Kirchhoff standby dissipation equals exact
   `0.0 W`, whereas `M_chk ≥ 1` signed comparators burn `2 M_chk g m_cmp p_bias > 0` standing Watts;
3. Every plaquette boundary loop on any `L × L` torus yields `0` star syndrome (`∂₁ ∘ ∂₂ = 0`),
   while the `d = 3` toric syndrome map injectively separates all `54` single-qubit Pauli errors. -/
theorem c9c_01_toric_xor4_zero_watt_cryogenic_stabilizer_and_homological_boundary_invariance
    {N : ℕ} (G G_cryo : OneLawHypergraph N) (CryoBank : Finset (Fin N))
    (odd_A odd_B syn : Fin N) (m_ex m_sh M_chk m_cmp L : ℕ) [NeZero L]
    (g gL tau z_pair p_bias : ℝ) (u z u_cryo z_clean : Fin N → ℝ)
    (q1 q2 q3 q4 : Bool) (c_plaq : Fin L → Fin L → Bool) (r_tor col_tor : Fin L)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hzp : 0 ≤ z_pair)
    (hinc : G.incoming syn =
      [⟨TermSign.pos, m_ex, [odd_A]⟩, ⟨TermSign.pos, m_ex, [odd_B]⟩,
       ⟨TermSign.zero, m_sh, [odd_A, odd_B]⟩])
    (hu0 : u syn = 0)
    (hA : z odd_A = if xor q1 q2 then z_pair else 0)
    (hB : z odd_B = if xor q3 q4 then z_pair else 0)
    (h_one : tau < (g * (m_ex : ℝ) * z_pair) / (gL + g * (m_ex : ℝ) * z_pair))
    (h_two : (2 * g * (m_ex : ℝ) * z_pair) /
        (gL + g * (2 * (m_ex : ℝ) * z_pair + (m_sh : ℝ) * (z_pair * z_pair))) ≤ tau)
    (hu_cryo : ∀ v ∈ CryoBank, u_cryo v = 0)
    (hposG : ∀ v ∈ CryoBank, ∀ e ∈ G_cryo.incoming v, e.sign ≠ TermSign.neg)
    (hquiescent : ∀ v ∈ CryoBank, ∀ e ∈ G_cryo.incoming v, e.sign = TermSign.pos →
      ∃ q ∈ e.factors, z_clean q = 0)
    (hM_chk : 1 ≤ M_chk) (hm_cmp : 1 ≤ m_cmp) (hp_bias : 0 < p_bias) :
    (((q1 = false ∧ q2 = false ∧ q3 = false ∧ q4 = false) →
        G.signedSum z syn = 0 ∧ ol1Step g gL tau G u z syn = 0) ∧
      (0 < ol1Step g gL tau G u z syn ↔ xor (xor q1 q2) (xor q3 q4) = true)) ∧
    ((∑ v ∈ CryoBank,
        (let G_pos := u_cryo v + g * G_cryo.signedSum z_clean v
         let G_gnd := gL + g * (G_cryo.denomSum z_clean v - G_cryo.signedSum z_clean v)
         let V_star := G_pos / (G_pos + G_gnd)
         (1 - V_star) ^ 2 * G_pos + V_star ^ 2 * G_gnd)) = 0 ∧
      0 < 2 * (M_chk : ℝ) * g * (m_cmp : ℝ) * p_bias) ∧
    (r68_toricStarSyndrome L (r68_toricPlaqBoundary L c_plaq) r_tor col_tor = false ∧
      (∀ (qa qb : Fin 3 × Fin 3 × Bool) (pa pb : r68_Pauli),
        (∀ r col : Fin 3,
          r68_toricPlaqSyndrome 3 (r68_singleErrField qa (r68_hasX pa)) r col =
            r68_toricPlaqSyndrome 3 (r68_singleErrField qb (r68_hasX pb)) r col) →
        (∀ r col : Fin 3,
          r68_toricStarSyndrome 3 (r68_singleErrField qa (r68_hasZ pa)) r col =
            r68_toricStarSyndrome 3 (r68_singleErrField qb (r68_hasZ pb)) r col) →
        qa = qb ∧ pa = pb)) := by
  have hxor := r68_positive_cone_xor4_stabilizer_quiescent_and_16of16_parity
    G odd_A odd_B syn m_ex m_sh g gL tau z_pair u z q1 q2 q3 q4
    hg.le hgL htau hzp hinc hu0 hA hB h_one h_two
  have hcryo := r68_zero_watt_cryogenic_standby_vs_signed_comparator_burn
    G_cryo CryoBank g gL u_cryo z_clean hg hgL hu_cryo hposG hquiescent
  exact ⟨hxor, ⟨hcryo.2.1, hcryo.2.2 M_chk m_cmp p_bias hM_chk hm_cmp hp_bias⟩,
    ⟨r68_toric_homological_trivial_loop_zero_syndrome L c_plaq r_tor col_tor,
      r68_d3_toric_54_single_qubit_pauli_syndrome_injectivity⟩⟩

/-- **Cycle 8C.3 (`C8C_03` — `R80` Ratiometric Common-Mode Invariance & Shunt Trim × `MSL_4a` Weber Order):**
1. Simultaneous positive scaling `(lam * g, lam * gL, lam * u)` leaves `ol1Target` and `ol1Step`
   bit-identically invariant (`R80_01`);
2. Shared divisive shunting widens local leak-mismatch tolerance on a dual-rail comparator (`R80_03`),
   and autonomous positive-cone shunt trimming hits any feasible target `v_ref` with `0` residual (`R80_04`);
3. Fixed-threshold comparators incur mandatory Pelgrom scrap once `Delta > (I_hi - I_lo)/(I_hi + I_lo)`
   (`R80_05`), whereas ratiometric bridges maintain `0%` scrap for every `delta > -1` (`R80_06`);
4. `MSL_4a` preserves strict Weber winner order under arbitrary shared load `D_web ≥ 0` with
   `O(1 / M_web)` high-amplitude saturation compression. -/
theorem c8c_03_ratiometric_common_mode_invariance_shunt_trim_and_msl4_weber_order
    {N : ℕ} (G G_cal : OneLawHypergraph N) (m_sh m_trim : ℕ)
    (g gL gL0 gL1 tau lam u_in v_ref I_lo I_hi Delta theta R_lo R_mid R_hi delta A1 A2 D_web M_web : ℝ)
    (u z u_cal : Fin N → ℝ) (u2 z2 : Fin 2 → ℝ) (i fast cal : Fin N)
    (hlam : 0 < lam) (hg : 0 < g) (hgL : 0 < gL) (hgL0 : 0 < gL0) (hgL1 : 0 < gL1)
    (hu1_nn : 0 ≤ u2 1) (hu_lt : u2 1 < u2 0) (hz0 : 0 ≤ z2 0) (hz1 : 0 ≤ z2 1)
    (hm_sh : 1 ≤ m_sh) (hsum_pos : 0 < z2 0 + z2 1)
    (hm_trim : 1 ≤ m_trim) (hu_pos : 0 < u_in) (hv_pos : 0 < v_ref)
    (hv_le : v_ref ≤ u_in / (gL + u_in))
    (hu_fast : u_cal fast = u_in) (hinc : G_cal.incoming fast = [⟨TermSign.zero, m_trim, [cal]⟩])
    (hIlo : 0 < I_lo) (hIhl : I_lo < I_hi) (hDelta : (I_hi - I_lo) / (I_hi + I_lo) < Delta)
    (hRlo : 0 < R_lo) (hRlm : R_lo < R_mid) (hRmh : R_mid < R_hi) (hdel : -1 < delta)
    (hD_web : 0 ≤ D_web) (hM_web : 0 ≤ M_web) (hMA1 : M_web ≤ A1)
    (hA1 : 0 < A1) (hA12 : A1 < A2) :
    let G2 : OneLawHypergraph 2 := ⟨fun _ => [⟨TermSign.zero, m_sh, [0]⟩, ⟨TermSign.zero, m_sh, [1]⟩]⟩
    let D2 : ℝ := g * (m_sh : ℝ) * (z2 0 + z2 1)
    (ol1Target (lam * g) (lam * gL) G (fun j => lam * u j) z i = ol1Target g gL G u z i ∧
      ol1Step (lam * g) (lam * gL) tau G (fun j => lam * u j) z i = ol1Step g gL tau G u z i) ∧
    ((ol1Target g gL1 G2 u2 z2 1 < ol1Target g gL0 G2 u2 z2 0 ↔
        u2 1 * gL0 < u2 0 * gL1 + (u2 0 - u2 1) * D2) ∧
      u2 0 * gL1 < u2 0 * gL1 + (u2 0 - u2 1) * D2 ∧
      ∃ z_cal : ℝ, 0 ≤ z_cal ∧ ol1Target g gL G_cal u_cal (fun _ => z_cal) fast = v_ref) ∧
    (((1 - Delta) * I_hi < theta ∨ theta < (1 + Delta) * I_lo) ∧
      ((1 + delta) * R_lo) / ((1 + delta) * R_lo + (1 + delta) * R_mid) < 1 / 2 ∧
      1 / 2 < ((1 + delta) * R_hi) / ((1 + delta) * R_hi + (1 + delta) * R_mid)) ∧
    ((g * A1) / (gL + g * (A1 + D_web)) < (g * A2) / (gL + g * (A2 + D_web)) ∧
      (g * A2) / (gL + g * (A2 + D_web)) - (g * A1) / (gL + g * (A1 + D_web)) ≤
        (gL + g * D_web) / (gL + g * (M_web + D_web))) := by
  dsimp only
  have hcm := r80_ratiometric_common_mode_gain_scale_invariance_on_hypergraph G g gL tau lam hlam u z i
  have hcomp := r80_ratiometric_dual_rail_comparator_order_preservation_under_mismatch
    m_sh g gL0 gL1 u2 z2 hg.le hgL0 hgL1 hu1_nn hu_lt hz0 hz1
  dsimp only at hcomp
  have htrim := (r80_autonomous_shunt_trim_calibrator_monotone_gain_equalization_on_hypergraph
    G_cal m_trim g gL u_in v_ref u_cal fast cal hm_trim hg hgL hu_pos hv_pos hv_le hu_fast hinc).2
  have hpel := r80_pelgrom_mismatch_fixed_threshold_scrap_converse I_lo I_hi Delta theta hIlo hIhl hDelta
  have hrat := r80_ratiometric_bridge_zero_scrap_across_arbitrary_positive_mismatch
    R_lo R_mid R_hi delta hRlo hRlm hRmh hdel
  have hweb := msl4_weber_order_scale_invariance_and_compression
    g gL A1 A2 D_web 2 M_web hg hgL hD_web hM_web hMA1 hA1 hA12 (by norm_num)
  dsimp only at hweb
  exact ⟨hcm, ⟨hcomp.1, hcomp.2 hg hm_sh hsum_pos, htrim⟩,
    ⟨hpel, hrat.1, hrat.2⟩, ⟨hweb.1, hweb.2.2.2.2⟩⟩

/-- **Family 08 (`d=5`) Capstone — Clean-Syndrome Idealized Zero-Power Quiescence vs. Unfrozen Percolation Converse:**
Composes `R82` clean-syndrome zero cluster growth and exact `0` idealized Level-1 passive Kirchhoff
dissipation with the `d >= 5` two-defect Manhattan pairing threshold and the unfrozen cluster
runaway percolation converse. -/
theorem ta_d5_cryo_qec_clean_zero_power_vs_unfrozen_percolation_converse
    {N : ℕ} (G_clean G_perc : OneLawHypergraph N)
    (DecNodes Synd : Finset (Fin N)) (d w w' m_g : ℕ)
    (g gL tau z_hi : ℝ) (u_c z_c u_p z_p : Fin N → ℝ) (src grow_c : Fin N)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hzhi : 0 < z_hi)
    (hu_c : ∀ c ∈ DecNodes, u_c c = 0)
    (hpos : ∀ c ∈ DecNodes, ∀ e ∈ G_clean.incoming c, e.sign ≠ TermSign.neg)
    (hgated : ∀ c ∈ DecNodes, ∀ e ∈ G_clean.incoming c, e.sign ≠ TermSign.zero → ∃ s ∈ Synd, s ∈ e.factors)
    (hclean : ∀ s ∈ Synd, z_c s = 0)
    (hd5 : 5 ≤ d) (hw2 : w ≤ 2) (hmin : w' ≤ w)
    (hu_p : u_p grow_c = 0)
    (hinc_p : G_perc.incoming grow_c = [⟨.pos, m_g, [src, src]⟩])
    (hsrc : z_hi ≤ z_p src)
    (hsustain : z_hi ≤ shrinkTau tau ((g * (m_g : ℝ) * z_hi ^ 2) / (gL + g * (m_g : ℝ) * z_hi ^ 2))) :
    ((∀ c ∈ DecNodes, ol1Step g gL tau G_clean u_c z_c c = 0) ∧
      (∑ c ∈ DecNodes,
        ((1 - ol1Target g gL G_clean u_c z_c c) ^ 2 * kirchhoffPosCond g G_clean u_c z_c c +
          (ol1Target g gL G_clean u_c z_c c) ^ 2 * kirchhoffGndCond g gL G_clean z_c c)) = 0) ∧
    (w + w' < d ∧ (3 - 2 < 2 ∧ 2 + (3 - 2) = 3)) ∧
    z_hi ≤ ol1Step g gL tau G_perc u_p z_p grow_c := by
  have hcl := r82_clean_syndrome_zero_cluster_growth_and_zero_cryo_watts_on_hypergraph
    G_clean DecNodes Synd g gL tau u_c z_c htau hu_c hpos hgated hclean
  have hd5t := r82_distance_five_two_defect_manhattan_pairing_threshold d w w' hd5 hw2 hmin
  have hrun := r82_unfrozen_cluster_runaway_percolation_converse_on_hypergraph
    G_perc m_g g gL tau z_hi u_p z_p src grow_c hg hgL hzhi hu_p hinc_p hsrc hsustain
  exact ⟨hcl, hd5t, hrun⟩

end TheiaAlgorithms.CryoQECAndPelgrom
