import Theia.Steering.Part11
import Theia.Steering.Part13
import Theia.Steering.Part21

/-!
# TheiaAlgorithms.FlowAndRouting — Max-Flow/Min-Cut & Bidirectional Shortest Paths

Unifies canonical back-pressured Ford-Fulkerson min-cut saturation (`R54`) with clockless
regenerative wavefront ignition (`R46`) and bidirectional meet-in-the-middle depth halving,
detour pruning, and disconnected zero-corridor-power quiescence (`R83`, Level 1 idealized
zero-off-conductance passive divider model).
-/

set_option autoImplicit false

namespace TheiaAlgorithms.FlowAndRouting

open scoped BigOperators
open Arche.Core
open Theia.Steering.Part09
open Theia.Steering.Part11
open Theia.Steering.Part13
open Theia.Steering.Part21

/-- **Cycle 10A.1 (`C10A_01` — `R54` Capacitated Flow Conservation, Back-Pressured Min-Cut Saturation & Blind Overflow):**
1. Any feasible conserved flow obeys exact cross-cut conservation and `r54_netOutflow flow s ≤ r54_cutCap cap S`;
2. Back-pressured `K`-corridor flow stays strictly inside `[0, c1 k]` and `[0, c2 k]`, attains the
   exact Ford–Fulkerson min-cut certificate `C_min = cutVal B_star`, and approaches `100%` min-cut
   saturation with exact residual `(a / (a + P)) * C_min`;
3. An un-backpressured blind splitter is insensitive to downstream buffer state `z buf` and
   overflows any finite buffer `B_max` in finite time `T`. -/
theorem c10a_01_ford_fulkerson_backpressured_mincut_and_blind_splitter_overflow
    {V K N : ℕ} (cap flow : Fin V → Fin V → ℝ) (S : Finset (Fin V)) (s t : Fin V)
    (c1 c2 : Fin K → ℝ) (a P g gL tau c_drain B_max : ℝ)
    (G : OneLawHypergraph N) (u z1 : Fin N → ℝ) (v buf : Fin N)
    (hs : s ∈ S) (ht : t ∉ S)
    (hcap : ∀ x y : Fin V, 0 ≤ flow x y ∧ flow x y ≤ cap x y)
    (hcons : ∀ w ∈ S, w ≠ s → (∑ y : Fin V, flow w y) = (∑ x : Fin V, flow x w))
    (hc1 : ∀ k : Fin K, 0 ≤ c1 k) (hc2 : ∀ k : Fin K, 0 ≤ c2 k)
    (ha : 0 < a) (hP : 0 ≤ P)
    (hnobp : ∀ e ∈ G.incoming v, buf ∉ e.factors)
    (hB : 0 < B_max)
    (hover : c_drain < ol1Step g gL tau G u z1 v) :
    let f : Fin K → ℝ := fun k => min (c1 k) (c2 k) * (P / (a + P))
    let C_min : ℝ := ∑ k : Fin K, min (c1 k) (c2 k)
    let cutVal : (Fin K → Bool) → ℝ := fun B => ∑ k : Fin K, (if B k then c2 k else c1 k)
    let B_star : Fin K → Bool := fun k => decide (c2 k ≤ c1 k)
    (r54_netOutflow flow s =
        (∑ x ∈ S, ∑ y ∈ Sᶜ, flow x y) - (∑ x ∈ Sᶜ, ∑ y ∈ S, flow x y) ∧
      r54_netOutflow flow s ≤ r54_cutCap cap S) ∧
    ((∀ k : Fin K, 0 ≤ f k ∧ f k ≤ c1 k ∧ f k ≤ c2 k) ∧
      (∀ B : Fin K → Bool, C_min ≤ cutVal B) ∧
      cutVal B_star = C_min ∧
      C_min - (∑ k : Fin K, f k) = (a / (a + P)) * C_min) ∧
    ((∀ z2 : Fin N → ℝ, (∀ j : Fin N, j ≠ buf → z1 j = z2 j) →
        ol1Step g gL tau G u z2 v = ol1Step g gL tau G u z1 v) ∧
      (∃ T : ℕ, B_max < (T : ℝ) * (ol1Step g gL tau G u z1 v - c_drain))) := by
  dsimp only
  have hcut := r54_capacitated_flow_conservation_st_cut_throughput_upper_bound
    cap flow S s t hs ht hcap hcons
  have hsat := r54_backpressured_multicorridor_exact_ford_fulkerson_mincut_saturation
    c1 c2 a P hc1 hc2 ha hP
  dsimp only at hsat
  have hblind := r54_unbackpressured_blind_splitter_congestion_insensitivity_and_overflow
    G g gL tau c_drain B_max u z1 v buf hnobp hB hover
  exact ⟨hcut, ⟨hsat.1, hsat.2.1, hsat.2.2.1, hsat.2.2.2.1⟩, hblind⟩

/-- **Family 02 Capstone — Bidirectional Meet-in-the-Middle Shortest-Path Halving, Detour Pruning & Disconnected Quiescence:**
Composes `R46` shortest-hop wavefront ignition with `R83` bidirectional midpoint depth halving,
mutual-shunt detour pruning to exact `0`, and disconnected-goal exact `0` idealized passive
Kirchhoff corridor dissipation (Level 1 zero-off-conductance model). -/
theorem ta_bidirectional_shortest_path_halving_and_zero_detour
    {V_t : Type*} {N V : ℕ}
    (dist_fn : V_t → V_t → ℕ) (s_v t_v v_mid v_det : V_t) (L : ℕ)
    (G_wf G_disc G_pr : OneLawHypergraph N) (dist_n : Fin N → ℕ)
    (fwd bwd bolt : Fin V → Fin N) (extraShunts : List (OneLawTerm N))
    (m_b m_pr : ℕ) (g gL tau zhi z_win : ℝ)
    (z0 u_d z_d u_p z_p : Fin N → ℝ) (fwd_d bwd_d win detour : Fin N)
    (hmid_s : dist_fn s_v v_mid = L / 2)
    (hmid_t : dist_fn v_mid t_v = L - L / 2)
    (hdet : L < dist_fn s_v v_det + dist_fn v_det t_v)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 < tau) (hzhi : 0 < zhi) (hzwin : 0 < z_win)
    (hz0_nn : ∀ i, 0 ≤ z0 i)
    (hexc : ∀ i : Fin N, ∀ e ∈ G_wf.incoming i, e.sign = TermSign.pos)
    (hsrc0 : ∀ s : Fin N, dist_n s = 0 → zhi ≤ z0 s)
    (hsrc_hold : ∀ s : Fin N, dist_n s = 0 →
      zhi ≤ ol1Step g gL tau G_wf (fun _ => 0) (fun j => if j = s then zhi else 0) s)
    (hpred_fire : ∀ v : Fin N, 0 < dist_n v → ∃ u : Fin N, dist_n u + 1 = dist_n v ∧
      zhi ≤ ol1Step g gL tau G_wf (fun _ => 0) (fun j => if j = u then zhi else 0) v)
    (hu_d : ∀ v : Fin V, u_d (bolt v) = 0)
    (hinc_d : ∀ v : Fin V, G_disc.incoming (bolt v) = [⟨.pos, m_b, [fwd v, bwd v]⟩])
    (hdisc : ∀ v : Fin V, z_d (fwd v) = 0 ∨ z_d (bwd v) = 0)
    (hu_p : u_p detour = 0) (hf_nn : 0 ≤ z_p fwd_d) (hb_nn : 0 ≤ z_p bwd_d)
    (hinc_p : G_pr.incoming detour =
      ⟨.pos, m_b, [fwd_d, bwd_d]⟩ :: ⟨.zero, m_pr, [win, win]⟩ :: extraShunts)
    (hextra : ∀ e ∈ extraShunts, e.sign = TermSign.zero)
    (hwin : z_win ≤ z_p win)
    (hprune : g * (m_b : ℝ) * (z_p fwd_d * z_p bwd_d) / tau - gL ≤ g * (m_pr : ℝ) * z_win ^ 2) :
    (dist_fn s_v v_mid ≤ (L + 1) / 2 ∧
      dist_fn v_mid t_v ≤ (L + 1) / 2 ∧
      dist_fn s_v v_mid + dist_fn v_mid t_v = L ∧
      dist_fn s_v v_mid + dist_fn v_mid t_v < dist_fn s_v v_det + dist_fn v_det t_v) ∧
    (∀ (t : ℕ) (v : Fin N),
      0 ≤ ol1Iter g gL tau G_wf (fun _ _ => 0) z0 t v ∧
      (dist_n v ≤ t → zhi ≤ ol1Iter g gL tau G_wf (fun _ _ => 0) z0 t v)) ∧
    ((∀ v : Fin V, ol1Step g gL tau G_disc u_d z_d (bolt v) = 0) ∧
      (∑ v : Fin V,
        ((1 - ol1Target g gL G_disc u_d z_d (bolt v)) ^ 2 * kirchhoffPosCond g G_disc u_d z_d (bolt v) +
          (ol1Target g gL G_disc u_d z_d (bolt v)) ^ 2 * kirchhoffGndCond g gL G_disc z_d (bolt v))) = 0) ∧
    ol1Step g gL tau G_pr u_p z_p detour = 0 := by
  have hhalf := r83_bidirectional_meet_in_the_middle_halved_depth_theorem
    dist_fn s_v t_v v_mid v_det L hmid_s hmid_t hdet
  have hwf := r46_regenerative_wavefront_exact_shortest_hop_ignition
    G_wf dist_n g gL tau zhi hg hgL htau.le hzhi z0 hz0_nn hexc hsrc0 hsrc_hold hpred_fire
  have hd := r83_disconnected_goal_zero_bolt_and_zero_kirchhoff_corridor_power_on_hypergraph
    G_disc fwd bwd bolt m_b g gL tau u_d z_d htau.le hu_d hinc_d hdisc
  have hp := r83_mutual_shunt_winner_corridor_prunes_longer_detour_branch_on_hypergraph
    G_pr extraShunts m_b m_pr g gL tau z_win u_p z_p fwd_d bwd_d win detour
    hg hgL htau hzwin hu_p hf_nn hb_nn hinc_p hextra hwin hprune
  exact ⟨hhalf, hwf, hd, hp⟩

end TheiaAlgorithms.FlowAndRouting
