import Arche.Phase.CTS01_05_PhaseAndQuorum
import Arche.Phase.CTS10_12_CubicQuotientLatency
import Arche.Phase.CTS13_14_ArityAndAsyncBFT
import Theia.Steering.Part13
import Theia.Steering.Part16

/-!
# TheiaAlgorithms.DistributedCoordination — TDMA, Quorum Trees, Sync/Async BFT & Matching

Unifies canonical `Reflux` Gale-Shapley / Huygens / TDMA laws (`C10A_02`, `C10A_03`) with
`Arche.Phase` `CTS_04a` TDMA symmetry breaking, `CTS_12` `2L-1` gain-restored quorum tree margin,
and `CTS_14a/b` synchronous vs. asynchronous relay temporal-skew BFT separation.
-/

set_option autoImplicit false

namespace TheiaAlgorithms.DistributedCoordination

open scoped BigOperators
open Arche.Core
open Arche.Phase.CTS01_05_PhaseAndQuorum
open Arche.Phase.CTS10_12_CubicQuotientLatency
open Arche.Phase.CTS13_14_ArityAndAsyncBFT
open Theia.Steering.Part13
open Theia.Steering.Part16

/-- **Cycle 10A.2 (`C10A_02` — Bipartite Exact Equilibrium vs. Odd-Cycle Holonomy Frustration & Chiral Entropy):**
1. **Exact/Bipartite Zero-Holonomy Fixed Points:** Dominating-preference inhibition fixed points
   coincide iff-equivalently with complete Gale–Shapley stable matchings (`R55_02`), and detailed
   balance forces Kolmogorov 3-cycle rate unity and exact `0` Schnakenberg entropy (`R65_01`);
2. **Odd-Cycle Frustration & Broken Detailed Balance:** Non-bipartite 3-agent cyclic Stable-Roommates
   admits `0/8` Boolean solutions and frustrates every 1-hot matching corner (`R55_06`), broken
   detailed balance yields strictly positive Schnakenberg entropy `iff f_fwd ≠ f_rev` (`R65_02`),
   and a directed 4-phase positive-cone ratchet drives strictly positive forward chiral current (`R65_04`). -/
theorem c10a_02_bipartite_gale_shapley_detailed_balance_vs_roommates_and_schnakenberg_ratchet
    {S : ℕ} (M m_sh m_s m_fwd m_er : ℕ)
    (prefP prefR : Fin M → Fin M → Fin M → Prop)
    (hirrP : ∀ i j : Fin M, ¬ prefP i j j)
    (htriP : ∀ i j1 j2 : Fin M, j1 ≠ j2 → prefP i j1 j2 ∨ prefP i j2 j1)
    (hirrR : ∀ j i : Fin M, ¬ prefR j i i)
    (htriR : ∀ j i1 i2 : Fin M, i1 ≠ i2 → prefR j i1 i2 ∨ prefR j i2 i1)
    (mu : Fin M → Fin M → Bool)
    (p : Fin S → ℝ) (W : Fin S → Fin S → ℝ)
    (hp : ∀ i : Fin S, 0 < p i) (hdb : ∀ i j : Fin S, p i * W i j = p j * W j i)
    (f_fwd f_rev g gL tau u0 z_hi z_act : ℝ)
    (hfwd : 0 < f_fwd) (hrev : 0 < f_rev)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hu0 : 0 < u0) (hu_ign : tau < u0 / (gL + u0))
    (hzact : 0 < z_act)
    (hign : tau < (g * (m_fwd : ℝ) * z_act ^ 2) / (gL + g * (m_fwd : ℝ) * z_act ^ 2)) :
    (r55_isCompleteStableMatching M prefP prefR mu ↔
      ∀ i j : Fin M,
        (mu i j = true ↔
          (∀ j' : Fin M, prefP i j' j → mu i j' = false) ∧
          (∀ i' : Fin M, prefR j i' i → mu i' j = false))) ∧
    ((∀ i j k : Fin S, W i j * W j k * W k i = W i k * W k j * W j i) ∧
      (1 / 2 : ℝ) * (∑ i : Fin S, ∑ j : Fin S,
        (p i * W i j - p j * W j i) * Real.log ((p i * W i j) / (p j * W j i))) = 0) ∧
    ((∀ e0 e1 e2 : Bool, ¬ (e0 = (!e1) ∧ e1 = (!e2) ∧ e2 = (!e0))) ∧
      (0 < (f_fwd - f_rev) * Real.log (f_fwd / f_rev) ↔ f_fwd ≠ f_rev) ∧
      (let G_rm : OneLawHypergraph 3 :=
         ⟨fun i =>
           if i = (0 : Fin 3) then [⟨TermSign.zero, m_sh, [1]⟩]
           else if i = (1 : Fin 3) then [⟨TermSign.zero, m_sh, [2]⟩]
           else [⟨TermSign.zero, m_sh, [0]⟩]⟩
       let u_rm : Fin 3 → ℝ := fun _ => u0
       ol1Step g gL tau G_rm u_rm (fun k => if k = 0 then z_hi else 0) ≠
         (fun k => if k = 0 then z_hi else 0)) ∧
      (let G_rat : OneLawHypergraph 4 :=
         ⟨fun i =>
           if i = (0 : Fin 4) then [⟨TermSign.pos, m_s, [0, 0]⟩, ⟨TermSign.pos, m_fwd, [3, 3]⟩, ⟨TermSign.zero, m_er, [1]⟩]
           else if i = (1 : Fin 4) then [⟨TermSign.pos, m_s, [1, 1]⟩, ⟨TermSign.pos, m_fwd, [0, 0]⟩, ⟨TermSign.zero, m_er, [2]⟩]
           else if i = (2 : Fin 4) then [⟨TermSign.pos, m_s, [2, 2]⟩, ⟨TermSign.pos, m_fwd, [1, 1]⟩, ⟨TermSign.zero, m_er, [3]⟩]
           else [⟨TermSign.pos, m_s, [3, 3]⟩, ⟨TermSign.pos, m_fwd, [2, 2]⟩, ⟨TermSign.zero, m_er, [0]⟩]⟩
       let z_rat : Fin 4 → ℝ := fun k => if k = 0 then z_act else 0
       let u0_rat : Fin 4 → ℝ := fun _ => 0
       0 < ol1Step g gL tau G_rat u0_rat z_rat 1 ∧
       ol1Step g gL tau G_rat u0_rat z_rat 3 = 0 ∧
       0 < ol1Step g gL tau G_rat u0_rat z_rat 1 - ol1Step g gL tau G_rat u0_rat z_rat 3)) := by
  have hgs := r55_dominating_inhibition_fixed_point_iff_complete_gale_shapley_stable_matching
    M prefP prefR hirrP htriP hirrR htriR mu
  have hrm := r55_nonbipartite_cyclic_three_roommates_zero_solution_and_corner_frustration
    m_sh g gL tau u0 z_hi hg.le hgL htau hu0 hu_ign
  dsimp only at hrm
  have hdb0 := r65_detailed_balance_zero_flux_kolmogorov_cycle_and_zero_entropy p W hp hdb
  have hbrk := r65_broken_detailed_balance_strictly_positive_schnakenberg_entropy_iff f_fwd f_rev hfwd hrev
  have hrat := r65_directed_positive_cone_phase_ratchet_forward_chiral_current
    m_s m_fwd m_er g gL tau z_act hg hgL htau hzact hign
  dsimp only at hrat
  exact ⟨hgs, ⟨hdb0.2.1, hdb0.2.2⟩, ⟨hrm.1, hbrk.2, hrm.2.1, hrat⟩⟩

/-- **Cycle 10A.3 (`C10A_03` — `R66` Huygens In-Phase Contraction vs. Anti-Phase TDMA Zero-Collision Multiplexing):**
1. Convex diffusive Huygens coupling conserves mean phase and contracts every pairwise lag by `(1 - κ)`;
2. Mutual quadratic phase-shunting enforces `≤ 1`-of-`M` shared-bus exclusivity at any fixed point,
   trailing advance-erase shunting releases the active slot automatically to exact `0.0`, and
   anti-phase `M`-slot TDMA gives every oscillator uniquely `1` slot per `M`-tick frame. -/
theorem c10a_03_huygens_synchronization_vs_tdma_zero_collision_and_antiphase_fairness
    {M N : ℕ} (hM : 1 ≤ M) (kappa g gL tau E_max z_bus : ℝ) (theta : Fin M → ℝ)
    (G G_rel : OneLawHypergraph N) (bus : Fin M → Fin N)
    (rivalShunts : List (OneLawTerm N)) (m_sh m_exc m_er : ℕ)
    (u z u_rel z_rel : Fin N → ℝ) (p0 ack1 bus0 : Fin N)
    (hkap0 : 0 ≤ kappa) (hkap1 : kappa ≤ 1)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 < tau) (hzbus : 0 < z_bus) (hE : 0 ≤ E_max)
    (hmut : ∀ m1 m2 : Fin M, m1 ≠ m2 →
      (⟨TermSign.zero, m_sh, [bus m1, bus m1]⟩ : OneLawTerm N) ∈ G.incoming (bus m2))
    (hdrive : ∀ m : Fin M, u (bus m) + g * G.signedSum z (bus m) ≤ E_max)
    (hwall : E_max / z_bus - gL < g * (m_sh : ℝ) * z_bus ^ 2)
    (hu_rel : u_rel bus0 = 0)
    (hinc_rel : G_rel.incoming bus0 =
      ⟨TermSign.pos, m_exc, [p0, p0]⟩ :: ⟨TermSign.zero, m_er, [ack1, ack1]⟩ :: rivalShunts)
    (hriv : ∀ e ∈ rivalShunts, e.sign = TermSign.zero)
    (hrel : g * (m_exc : ℝ) * (z_rel p0) ^ 2 / tau - gL ≤ g * (m_er : ℝ) * (z_rel ack1) ^ 2) :
    let mean : (Fin M → ℝ) → ℝ := fun th => (∑ j : Fin M, th j) / (M : ℝ)
    let theta' : Fin M → ℝ := fun i => (1 - kappa) * theta i + kappa * mean theta
    (mean theta' = mean theta ∧ ∀ i k : Fin M, |theta' i - theta' k| = (1 - kappa) * |theta i - theta k|) ∧
    ((ol1Step g gL tau G u z = z →
        ∀ m1 m2 : Fin M, z_bus ≤ z (bus m1) → z_bus ≤ z (bus m2) → m1 = m2) ∧
      ol1Step g gL tau G_rel u_rel z_rel bus0 = 0) ∧
    (∀ (k : ℕ) (m : Fin M),
      ((Finset.range M).filter fun s => (k * M + s) % M = m.1).card = 1) := by
  dsimp only
  have hhuy := r66_convex_diffusive_huygens_array_mean_conservation_and_diameter_decay
    hM kappa theta hkap0 hkap1
  dsimp only at hhuy
  have htdma := (r66_mutual_phaseshunt_tdma_shared_bus_zero_collision_invariant
    G bus m_sh g gL tau E_max z_bus u z hg htau.le hzbus hE hmut hdrive hwall).2
  have hrel0 := r66_self_advance_erase_shunt_slot_release_prevents_bus_monopolization
    G_rel rivalShunts m_exc m_er g gL tau u_rel z_rel p0 ack1 bus0 hg hgL htau hu_rel hinc_rel hriv hrel
  have hfair := (r66_antiphase_m_slot_tdma_schedule_zero_collision_and_exact_fairness M hM).2.2
  exact ⟨⟨hhuy.1, fun i k => (hhuy.2 i k).2⟩, ⟨htdma, hrel0⟩, hfair⟩

/-- **Family 07 Capstone — Gain-Restored `2L-1` Quorum Trees & Sync vs. Async Temporal-Skew BFT Separation:**
Composes `CTS_12` unrestored cubic decay vs. all-depth `2L-1` gain-restored quorum trees with
`CTS_14a` synchronous balanced-tree simultaneous quorum safety vs. asynchronous relay temporal-skew
forgery and `CTS_14b` composed arbitrary-`f` native arity-3 `m <= 8` async BFT commit machine. -/
theorem ta_distributed_tdma_quorum_tree_and_bft_sync_async_separation
    (N f L : ℕ) (hN_quorum : 2 * f + 1 ≤ N) (hL_cap : 2 * f + 1 ≤ 3 ^ (L + 1))
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 64) :
    let cubicStep : ℝ → ℝ := fun x =>
      shrinkTau tau ((g * (8 * x ^ 3)) / (gL + g * (8 * x ^ 3)))
    let q := 2 * f + 1
    let G_bft := bftNativeRelayCommitHypergraph 3 8 N q L
    (∀ x0 : ℝ, 0 ≤ x0 →
      (∀ d : ℕ, 0 ≤ (cubicStep^[d]) x0 ∧ (cubicStep^[d]) x0 ≤ (19 / 20) ^ d * x0) ∧
      Filter.Tendsto (fun d : ℕ => (cubicStep^[d]) x0) Filter.atTop (nhds 0)) ∧
    (∀ (L_s : ℕ) (leafTraj : ℕ → Fin (grTreeSize 3 L_s) → ℝ)
        (z_init : Fin (grTreeSize 3 L_s) → ℝ),
      (∀ i, i ∉ grLeafList 3 L_s → z_init i = 0) →
      (∀ t : ℕ, ∃ v ∈ grLeafList 3 L_s, leafTraj t v = 0) →
      ∀ t : ℕ, ol1LeafDrivenIter 3 8 L_s g gL tau leafTraj z_init t (grRootCoord 3 L_s) = 0) ∧
    (1 ≤ bftQuorumCount N q ∧
      ∀ idx : Fin (bftMachineSize 3 N q L),
        ((G_bft.incoming idx).map OneLawTerm.factors).Nodup ∧
        ∀ e ∈ G_bft.incoming idx,
          e.sign = TermSign.pos ∧ e.mult ≤ 8 ∧ 1 ≤ e.factors.length ∧ e.factors.length ≤ 3) := by
  dsimp only
  have h12 := cts12_unrestored_cubic_decay_vs_all_depth_2L_minus_1_gain_restored_quorum_tree_margin
    g gL tau hg hgL htau0 htau1
  have h14a := cts14a_synchronous_balanced_tree_simultaneous_quorum_vs_async_relay_temporal_skew_forgery
    g gL tau hg hgL htau0 htau1
  have h14b := cts14b_composed_arbitrary_f_native_arity3_mult8_async_bft_relay_commit_machine
    N f L hN_quorum hL_cap g gL tau hg hgL htau0 htau1
  exact ⟨h12.1, fun L_s leafTraj z_init hzi hmiss => (h14a.1 L_s leafTraj z_init).2 hzi hmiss,
    ⟨h14b.1, h14b.2.2.1⟩⟩

end TheiaAlgorithms.DistributedCoordination
