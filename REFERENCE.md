# theia-algorithms: Technical Reference

Package coordinates, public CLI and Python API reference, formal mathematical boundaries, compiled Lean 4 theorem anchors, and extended runnable verification scripts for **`theia-algorithms` (`v0.1.4`)**. For a short plain-English overview, see [README.md](README.md).

---

## 1. Package & Build Coordinates

| Field | Value |
| :--- | :--- |
| PyPI distribution | `theia-algorithms` (`v0.1.4`) |
| Python import | `import theia_algorithms as ta` |
| CLI entry points | `theia-algorithms` / `python -I -B -O -m theia_algorithms {self-check,scoping}` |
| Spoke plugin hook | `[project.entry-points."theia_dynamics.spokes"]` -> `algorithms = "theia_algorithms.spoke:get_spoke"` |
| GitHub repository | `https://github.com/OperatorPhoenix/theia-algorithms` |
| Python & runtime | Python `>= 3.10` (`3.10–3.12` verified under `-I -B -O`; zero `torch` dependency) |
| Upstream Python pins | `numpy >= 1.24`, `arche-dynamics >= 0.1.6, < 0.2`, `theia-dynamics >= 0.1.6, < 0.2` |
| Lean 4 root & toolchain | `lake build TheiaAlgorithms --wfail` (`leanprover/lean4:v4.32.1`) |
| Compiled Lean inventory | `6` modules, `16` primary theorems (`16 law`, `0 point`), `21` total declarations (`5` compiler auxiliaries), `0 sorry`, standard axioms `[Classical.choice, Quot.sound, propext]` |
| License | `MITNC-1.1` (`LicenseRef-MITNC-1.1`; see `LICENSE` and `CITATION.cff`) |

```bash
pip install arche-dynamics theia-dynamics theia-algorithms
python -I -B -O -m theia_algorithms self-check
python -I -B -O -m theia_algorithms scoping
lake build TheiaAlgorithms --wfail
```

Standalone reproduction driver in the package tree: `examples/reproduce_algorithms_and_hardware.py`.

---

## 2. Public CLI, Python API & Four-Level Hardware Claim Scoping

### 2.1 CLI Subcommands
- `theia-algorithms self-check`: runs `run_all_ten_family_demos()` across all 10 certified families and verifies every `Semantic C14 v3` receipt (`all_pass == True` returns exit code `0`).
- `theia-algorithms scoping`: prints the four-level `HARDWARE_CLAIM_LEVELS` contract as JSON.

### 2.2 Four-Level Hardware Claim Scoping (`theia_algorithms.scoping`)
Every power, cryogenic, analog, and circuit receipt embeds `build_hardware_claim_scope(...)` and enforces fail-closed separation across four levels:

| Level | Constant | Formal Scope | Claimed? |
| :---: | :--- | :--- | :---: |
| 1 | `LEVEL_1_IDEALIZED_MATH` | Idealized mathematical circuit model (`G_off = 0`, `G_pos = 0` passive two-rail divider, normalized `V_DD = 1 V`, `G_0 = 1 S`, `ZERO_POWER_MODEL_PRECONDITIONS`) | Yes (Lean 4 proved) |
| 2 | `LEVEL_2_EXECUTABLE_SIM` | Exact `fractions.Fraction` / `float32` simulation cross-checked against independent exact Python oracles | Yes (Verified) |
| 3 | `LEVEL_3_BEHAVIORAL_RTL` | Fixed-point / netlist behavioral parity | Yes (Behavioral only) |
| 4 | `LEVEL_4_PHYSICAL_BENCH` | Fabricated CMOS/memristive silicon, subthreshold/gate leakage, wire parasitics, dilution-refrigerator cooling power | NONE CLAIMED (`physical_bench_measured = False`) |

### 2.3 Public Python API (`theia_algorithms.__all__`)

| Module | Exported Symbols |
| :--- | :--- |
| `admission.py` | `AlgorithmsRefusal`, `algo_check`, `require_int_strict`, `require_exact_fraction`, `require_nonneg_fraction`, `require_pos_fraction`, `require_vector_1d`, `require_matrix_2d` |
| `semantic_c14.py` | `SEMANTIC_C14_V3_SCHEMA`, `VALID_PROVENANCE_CLASSES`, `VALID_INTERPRETATION_TIERS`, `build_algorithms_semantic_c14_v3_receipt`, `verify_algorithms_semantic_c14_v3_receipt` (statuses separate `"exact"` from fail-closed `"bounded_incomplete"` / refusal) |
| `flow_and_routing.py` | `edmonds_karp_exact_oracle`, `solve_backpressured_max_flow`, `demonstrate_blind_splitter_overflow_counterexample`, `dijkstra_exact_oracle`, `compile_clockless_shortest_path`, `solve_bidirectional_shortest_path` |
| `deduction_and_inference.py` | `HornClause`, `parse_horn_clauses_text`, `horn_sat_exact_oracle`, `solve_horn_sat_certified`, `demonstrate_non_horn_frustration_counterexample`, `datalog_warshall_exact_oracle`, `solve_stratified_datalog_certified`, `viterbi_exact_dp_oracle`, `compile_viterbi_trellis_column`, `solve_viterbi_trellis_certified`, `demonstrate_greedy_emission_trap_counterexample` |
| `causal_and_control.py` | `dag_scm_exact_oracle`, `apply_pearl_do_hypergraph_surgery`, `certify_pearl_do_intervention`, `demonstrate_simpson_backdoor_sign_reversal_counterexample`, `cbf_discrete_exact_oracle`, `synthesize_qp_free_cbf_shield_certified`, `demonstrate_unshielded_cbf_breach_counterexample` |
| `distributed_and_bft.py` | `certify_tdma_symmetry_breaking`, `certify_gain_restored_quorum_tree`, `certify_bft_sync_vs_async_commit` |
| `hardware_qec_pelgrom.py` | `toric_d3_syndrome_exact_oracle`, `certify_cryo_qec_d3_toric`, `certify_cryo_qec_d5_cluster_decoder`, `pelgrom_ratiometric_exact_oracle`, `certify_pelgrom_mismatch_calibration` |
| `coding_sensing_kirchhoff.py` | `C5_SHANNON_CODE`, `AG23_LINES`, `certify_c5_zero_error_capacity`, `demonstrate_c5_confusable_tie_counterexample`, `certify_hamming74_ecc`, `certify_tanner_ldpc_ecc`, `certify_ag23_compressed_sensing`, `certify_passive_kirchhoff_crossbar` |
| `demos.py` | `run_all_ten_family_demos` |

---

## 3. Formal Mathematical Boundaries & Ten-Family Execution Matrix

### 3.1 Formal Boundary Contracts (`TALG-B01..TALG-B05`)

| Boundary ID | Formal Scope & Failure Condition |
| :--- | :--- |
| `TALG-B01` | Level-1 zero-power precondition: `"0"` quiescent power claims (`certify_passive_kirchhoff_crossbar`, `certify_cryo_qec_d3_toric`, `certify_cryo_qec_d5_cluster_decoder`, disconnected `solve_bidirectional_shortest_path`) require `G_off = 0`, `G_pos = 0`, and clean quiescent drive at Level 1. Active bit erasure and phase ratchets dissipate positive Joule heat even at Level 1; Level 4 (`physical_bench_measured`) is `False`. |
| `TALG-B02` | Native fan-in and multiplicity splitting: primitive positive-cone edges obey `s in {0, +1}`, integer multiplicity `1 <= m <= 8`, and factor arity `k <= 3`. Aggregate pure shunts `d > 8` (e.g., CBF shield `m_sh_min = 15` at `S_max = 8, v_safe = 1/3, z_haz = 1, g = 11/32, g_L = 1/2, tau = 2^-20`) split additively into `ceil(d / 8)` parallel edges (`8 + 7 = 15`). Horn clauses with `> 3` premises split via Tseitin auxiliary nodes; single-hop cubic memory fails for `m <= 8 < 108/11` and needs 2-copy distinct-tuple wiring. |
| `TALG-B03` | Monotonicity, acyclicity, and latency walls: definite Horn-SAT compiles monotonically; any signed negation edge triggers oscillation (NP-complete 3-SAT excluded). Stratified Datalog separates monotone Stratum 1 from pure-shunt anti-join Stratum 2. Pearl `do(X)` enforces Kahn DAG acyclicity and refuses cycles fail-closed. Gain-restored ternary quorum trees have merge depth `L = ceil(log_3 K)`, `O(3^L)` nodes, and physical latency `T = 2L - 1` (`27` leaves -> `5` ticks). |
| `TALG-B04` | Async BFT and Cryo-QEC scope: un-epoch-gated async relay holding admits temporal-skew commit forgery; epoch gating closes fixed-support single-epoch BFT while multi-epoch rotating-active reset remains open. The `d = 3` toric QEC verifier checks `54/54` single-Pauli syndrome injectivity (weight `>= 2` and weight-3 logical loops fail). The `d = 5` verifier certifies single-pair Manhattan separation `<= 2` and refutes 4-defect pairs or separation `> 2` (not general minimum-weight perfect matching). |
| `TALG-B05` | Coding, sensing, and mismatch converses: fixed comparators with `(I_lo, I_hi) = (1, 2)` scrap above `Delta_crit = 1/3`, while ratiometric Pelgrom dividers keep `0` residual across `+-50%` (verified at `2^-600` and `10^200`). Hamming `[7,4,3]` heals 1-bit faults and aliases on 2-bit faults; `C_5` confusable pairs tie; `AG(2,3)` 3-line collinearity creates ghost supports; signed negative edges break passive 2-rail KCL realizability. |

### 3.2 Ten-Family Execution Grain & Planted Refutation Matrix

| # | Family | Proved Positive Regime | Converse / Planted Refutation | Python Execution Grain |
| :-: | :--- | :--- | :--- | :--- |
| 1 | Network Flow | Back-pressured 2-stage disjoint `K`-corridor min-cut saturation (`max_flow <= min_cut`) | Blind splitter overflows buffer at tick `21` | Exact `Fraction` Edmonds–Karp oracle + closed-form back-pressure scaling |
| 2 | Shortest Paths | Clockless wavefront ignition, bidirectional depth halving (`<= ceil(d/2)`), zero detour | Disconnected graph stays quiescent (`0` Level-1 power); negative weights refused | Exact bidirectional BFS/Dijkstra vs. `dijkstra_exact_oracle` |
| 3 | Horn-SAT & Datalog | Pure-excitatory Knaster–Tarski least model + 2-stratum pure-shunt anti-join | Signed negation edge oscillates; premature unstratified anti-join glitches | Full positive-cone hypergraph rollouts + Dowling–Gallier / Warshall oracles |
| 4 | Tropical Viterbi | Order-3 zero-`log(0)` forbidden-transition pruning + deterministic tie tracking | Myopic greedy argmax stalls at `score 4` vs. optimal `score 8` | Exact rational DP oracle + local Order-3 Lean laws |
| 5 | Pearl `do(X)` | Surgical incoming-edge clamping, zero non-descendant collateral, Kahn acyclicity | Simpson backdoor sign reversal (`+23/50` obs vs. `-1/10` causal, bias `+14/25`); cycles refused | Exact linear DAG SCM oracle + positive-cone hypergraph surgery |
| 6 | QP-Free CBF | Closed-form minimal integer pure-shunt shield (`m_sh_min = 15`), zero interior invasiveness | Unshielded nominal controller breaches barrier at tick `4` | Exact closed-form synthesis + discrete forward-invariance oracle |
| 7 | TDMA, Quorums & BFT | Symmetry-broken TDMA, `T = 2L - 1` gain-restored trees, epoch-gated async BFT | Uniform TDMA seed locks to `[0,0,0]`; un-gated async relays forge temporal-skew commit | Full positive-cone hypergraph rollouts |
| 8 | Cryo-QEC `d=3, 5` | `3x3` toric `XOR4` (`54/54` single-Pauli injectivity); `d=5` single-pair Manhattan `<= 2` | Weight `>= 2` / logical loops fail `d=3`; `d=5` refutes 4-defect pairs & distance `> 2` | Exact `GF(2)` syndrome lookup (`d=3`) & single-pair Manhattan verifier (`d=5`) |
| 9 | Pelgrom Mismatch | Common-mode scale invariance + closed-form pure-shunt trim across `+-50%` | Fixed comparator scraps above `1/3`; infeasible `v_ref` refused | Exact rational hypergraph/nodal evaluation (Levels 1–2) |
| 10 | `C_5`, Hamming, LDPC, `AG(2,3)`, KCL | `C_5` (`25/25`), Hamming `[7,4,3]` (`128/128`), girth-6 LDPC, `AG(2,3)` 2-sparse (`mu = 1/3`), 2-rail KCL | Confusable `C_5` ties, 2-bit Hamming aliasing, even stopping sets, 3-line `AG(2,3)` ghosts, signed KCL failure | Exact `GF(2)` / combinatorial oracles + full hypergraph rollouts (`AG(2,3)`, KCL) |

---

## 4. Compiled Lean 4 Theorem Anchors & Manuscript Crosswalk

All `16` primary theorems below match `public_theorem_index.json` verbatim (`0 sorry`, standard axioms `[Classical.choice, Quot.sound, propext]`, `16/16` `mathematical_extent = "law"`). They correspond to companion manuscript **`P02`** (*Positive-Cone Clockless Computation*, constructions `R36`, `R44`, `R46`, `R51`, `R54`, `R58`, `R63`, `R64`, `R66`–`R69`, `R72`, `R75`, `R80`, `R82`, `R83` and substrate laws `CTS_10a/b`, `CTS_12`, `CTS_14a/b`):

| Lean 4 Module | Compiled Primary Theorem FQN | Extent |
| :--- | :--- | :---: |
| `TheiaAlgorithms.FlowAndRouting` | `TheiaAlgorithms.FlowAndRouting.c10a_01_ford_fulkerson_backpressured_mincut_and_blind_splitter_overflow` | `law` |
| `TheiaAlgorithms.FlowAndRouting` | `TheiaAlgorithms.FlowAndRouting.ta_bidirectional_shortest_path_halving_and_zero_detour` | `law` |
| `TheiaAlgorithms.DeductionAndInference` | `TheiaAlgorithms.DeductionAndInference.ta_horn_sat_and_stratified_datalog_fixed_point_vs_converse` | `law` |
| `TheiaAlgorithms.DeductionAndInference` | `TheiaAlgorithms.DeductionAndInference.c9c_02_tropical_viterbi_bellman_trellis_pruning_and_greedy_trap_recovery` | `law` |
| `TheiaAlgorithms.CausalAndControl` | `TheiaAlgorithms.CausalAndControl.ta_pearl_do_surgery_backdoor_recovery_and_zero_collateral` | `law` |
| `TheiaAlgorithms.CausalAndControl` | `TheiaAlgorithms.CausalAndControl.ta_qp_free_cbf_invariance_and_unshielded_breach_converse` | `law` |
| `TheiaAlgorithms.DistributedCoordination` | `TheiaAlgorithms.DistributedCoordination.c10a_02_bipartite_gale_shapley_detailed_balance_vs_roommates_and_schnakenberg_ratchet` | `law` |
| `TheiaAlgorithms.DistributedCoordination` | `TheiaAlgorithms.DistributedCoordination.c10a_03_huygens_synchronization_vs_tdma_zero_collision_and_antiphase_fairness` | `law` |
| `TheiaAlgorithms.DistributedCoordination` | `TheiaAlgorithms.DistributedCoordination.ta_distributed_tdma_quorum_tree_and_bft_sync_async_separation` | `law` |
| `TheiaAlgorithms.CryoQECAndPelgrom` | `TheiaAlgorithms.CryoQECAndPelgrom.c9c_01_toric_xor4_zero_watt_cryogenic_stabilizer_and_homological_boundary_invariance` | `law` |
| `TheiaAlgorithms.CryoQECAndPelgrom` | `TheiaAlgorithms.CryoQECAndPelgrom.ta_d5_cryo_qec_clean_zero_power_vs_unfrozen_percolation_converse` | `law` |
| `TheiaAlgorithms.CryoQECAndPelgrom` | `TheiaAlgorithms.CryoQECAndPelgrom.c8c_03_ratiometric_common_mode_invariance_shunt_trim_and_msl4_weber_order` | `law` |
| `TheiaAlgorithms.CodingSensingAndKirchhoff` | `TheiaAlgorithms.CodingSensingAndKirchhoff.c10a_04_hamming74_order3_syndrome_intersection_clean_zero_disturb_and_rate_advantage` | `law` |
| `TheiaAlgorithms.CodingSensingAndKirchhoff` | `TheiaAlgorithms.CodingSensingAndKirchhoff.c10a_05_order3_2sparse_zero_ghost_and_explaining_away_deadzone` | `law` |
| `TheiaAlgorithms.CodingSensingAndKirchhoff` | `TheiaAlgorithms.CodingSensingAndKirchhoff.c10a_07_donoho_elad_coherence_uniqueness_and_hamming_two_bit_aliasing_converse` | `law` |
| `TheiaAlgorithms.CodingSensingAndKirchhoff` | `TheiaAlgorithms.CodingSensingAndKirchhoff.ta_c5_zero_error_tanner_ldpc_and_passive_kirchhoff_divider` | `law` |

Phoenix directed the scientific questions, mathematical architecture, and adversarial falsification standards. Formal Lean 4 proofs and executable Python verifiers were co-developed with AI research agents and checked independently by the Lean 4 kernel (`0 sorry`, standard axioms) and exact rational/`GF(2)` oracles. Software and Lean 4 sources are licensed under `MITNC-1.1` (`LicenseRef-MITNC-1.1`); explanatory prose and companion manuscript `P02` under `MITNC-1.1`.




### Citation and External Literature

Cite this repository via [`CITATION.cff`](CITATION.cff) (or GitHub's *Cite this repository* sidebar) as `Phoenix (2027), theia-algorithms, https://github.com/OperatorPhoenix/theia-algorithms`. Primary external literature engaged across this package and companion manuscript P02 includes Hamming (1950, DOI `10.1002/j.1538-7305.1950.tb00463.x`), Ford and Fulkerson (1956, DOI `10.4153/CJM-1956-045-5`), Shannon (1956, DOI `10.1109/TIT.1956.1056798`), Gale and Shapley (1962, DOI `10.2307/2312726`), Viterbi (1967, DOI `10.1109/TIT.1967.1054010`), Landauer (1961), Pelgrom, Duinmaijer, and Welbers (1989, DOI `10.1109/JSSC.1989.572629`), and Pearl (2009, DOI `10.1017/CBO9780511803161`). Full bibliographic records and BibTeX templates live in [`open-library/REFERENCES.md`](https://github.com/OperatorPhoenix/open-library/blob/main/REFERENCES.md).

---

## 5. Extended Verification Recipes

All snippets below run offline under `python -B -O` (`exit 0`, zero bare `assert`s).

### 5.1 Full Ten-Family Suite & Hardware Scope Audit
```python
import theia_algorithms as ta

rep = ta.run_all_ten_family_demos()
if not (rep["all_pass"] and rep["families_covered"] == 10 and rep["receipts_verified"] == rep["receipts_total"]):
    raise RuntimeError(f"Expected all_pass=True across 10 families, got {rep}")
print("families =", rep["families_covered"], "receipts =", rep["receipts_verified"], "all_pass =", rep["all_pass"])
```

### 5.2 Max-Flow, Pelgrom `+-50%` Scoping & Planted Failure Counterexamples
```python
from fractions import Fraction
import theia_algorithms as ta

flow = ta.solve_backpressured_max_flow(
    4, [(0, 1, 5), (0, 2, 4), (1, 2, 2), (1, 3, 3), (2, 3, 6)], 0, 3
)
if not (flow["holds"] and ta.verify_algorithms_semantic_c14_v3_receipt(flow["receipt"])):
    raise RuntimeError("Back-pressured max-flow receipt failed")

pelg = ta.certify_pelgrom_mismatch_calibration(mismatch_delta=Fraction(1, 2))
if not (pelg["holds"] and pelg["hardware_claim_scope"]["physical_bench_measured"] is False):
    raise RuntimeError("Pelgrom calibration or Level-4 scope guard failed")

# Planted counterexamples: blind flow overflow, unshielded CBF breach, Simpson sign reversal, greedy Viterbi trap
c_flow = ta.demonstrate_blind_splitter_overflow_counterexample()
c_cbf = ta.demonstrate_unshielded_cbf_breach_counterexample()
c_simpson = ta.demonstrate_simpson_backdoor_sign_reversal_counterexample()
c_viterbi = ta.demonstrate_greedy_emission_trap_counterexample()
print(
    "max_flow =", flow["max_flow_exact"],
    "pelg_ok =", pelg["holds"],
    "counterexamples =", (bool(c_flow), bool(c_cbf), bool(c_simpson), bool(c_viterbi)),
)
```
