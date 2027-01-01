# theia-algorithms

**Local saturating dynamics for classical algorithms, control barriers, and idealized analog circuits.**

`theia-algorithms` implements ten classic computational families inside bounded, non-negative saturating hypergraphs with no global clocks, negative weights, or online optimizers. It covers max-flow, shortest paths, Horn-SAT, Viterbi inference, Pearl causal clamping, control safety barriers, and error-correcting decoders. Each solver checks its answer against an independent exact rational or `GF(2)` Python oracle, paired with Lean 4 proofs and counterexamples where the construction stops working.

> Looking for API signatures, Lean 4 theorem tables, boundary contracts, or extra scripts? Start with [REFERENCE.md](REFERENCE.md).

## Where Standard Solvers and Fixed Thresholds Break

Conventional control filters, trellis decoders, and analog comparators depend on online quadratic programs, fixed decision thresholds, or unbounded logarithms that fail at edge cases. Positive-cone divisive dynamics replace each mechanism with a local ratio of activating drive to denominator load:

| Problem | Failure in Standard Designs | Positive-Cone Divisive Alternative |
| :--- | :--- | :--- |
| Control safety barriers | Need an online quadratic program at every tick; unshielded controllers breach safety at tick `4`. | Closed-form integer pure-shunt shield (`m = 15`, split `8 + 7`) preserves safety with zero interior invasiveness. |
| Analog mismatch calibration | Fixed-threshold comparators hit mandatory scrap once transistor mismatch exceeds `33.3%` (`1/3`). | Ratiometric two-rail dividers cancel common-mode scale shifts across `±50%` Pelgrom corners with `0` residual. |
| Viterbi trellis inference | Myopic greedy steps stall at score `4` (optimal `8`); forbidden edges trigger `log(0)` singularities. | Order-3 multiplicative gates zero out forbidden moves with no logarithms and no greedy trap. |
| Network flow and consensus | Blind splitters overflow at tick `21`; un-gated async relays let rotating minorities forge quorums. | Back-pressured corridors saturate exact min-cuts; restored ternary trees vote in `2L - 1` ticks with epoch-gated BFT. |

The same package covers bidirectional shortest paths, stratified Datalog, Simpson backdoor causal surgery, distance-3/5 cryogenic QEC syndrome models, `C_5` zero-error capacity, Hamming `[7,4,3]` and Tanner LDPC codes, `AG(2,3)` sparse sensing, and passive Kirchhoff crossbars.

## Quickstart

```bash
pip install arche-dynamics theia-dynamics theia-algorithms
theia-algorithms self-check
```

```python
from fractions import Fraction
import theia_algorithms as ta

# 1. Exact back-pressured max-flow verified against an independent Edmonds-Karp oracle
flow = ta.solve_backpressured_max_flow(
    4, [(0, 1, 5), (0, 2, 4), (1, 2, 2), (1, 3, 3), (2, 3, 6)], 0, 3
)

# 2. Closed-form QP-free control barrier shield (minimal integer shunt weight = 15)
cbf = ta.synthesize_qp_free_cbf_shield_certified(8, Fraction(1, 3))

# 3. Ratiometric +-50% Pelgrom analog mismatch calibration (strictly idealized circuit scope)
pelg = ta.certify_pelgrom_mismatch_calibration(mismatch_delta=Fraction(1, 2))
print("max_flow =", flow["max_flow_exact"], "cbf_shunt =", cbf["m_sh_min"], "pelg_ok =", pelg["holds"])
```

## Assumptions and Failure Walls

Every zero-quiescent-power identity (passive Kirchhoff dividers, clean-syndrome QEC stabilizers, disconnected shortest-path corridors) holds only for idealized circuit equations with zero off-conductance (`G_off = 0`). Irreversible bit erasure dissipates positive Joule heat even in that idealized model. No physical CMOS leakage, SPICE parasitic, or bench measurement is claimed.

Definite Horn-SAT converges monotonically to its least model. Adding a single signed negation edge breaks monotonicity and triggers oscillation, which marks why NP-complete 3-SAT does not reduce cheaply here. Pearl `do(X)` clamping recovers causal effects on acyclic graphs and refuses cycles. Hamming `[7,4,3]` heals 1-bit errors and aliases on 2-bit faults.

The distance-3 toric QEC verifier checks all `54/54` single-Pauli syndromes, whereas the distance-5 verifier checks single-pair Manhattan separation `<= 2` (it is not a general minimum-weight perfect matching decoder). Primitive weights obey integer multiplicity `<= 8` and arity `<= 3`, so larger aggregate shunts or wide clauses split into parallel shunts or auxiliary nodes. All core laws are proved with zero `sorry` in Lean 4 and checked in exact rational or `GF(2)` arithmetic; see [REFERENCE.md](REFERENCE.md) for theorem names and boundary IDs.

## In the Wider Library

Denominator-shunting ratios that cancel transistor mismatch in a crossbar also keep safety filters non-invasive in control, balance enzyme occupancy pools in biochemistry, and expose bottleneck cliffs in coupled organizations. Working through one family here transfers intuition across all four domains.

- Companion manuscript `P02` (*Positive-Cone Clockless Computation*) in [OperatorPhoenix/open-library](https://github.com/OperatorPhoenix/open-library)
- Upstream foundations: [arche-dynamics](https://github.com/OperatorPhoenix/arche-dynamics) and [theia](https://github.com/OperatorPhoenix/theia) (`pip install theia-dynamics`)
- Adjacent repositories: [theia-silicon](https://github.com/OperatorPhoenix/theia-silicon), [theia-biophysics](https://github.com/OperatorPhoenix/theia-biophysics), and [economic-networks](https://github.com/OperatorPhoenix/economic-networks)
- Technical specification and license: [REFERENCE.md](REFERENCE.md), `MITNC-1.1` (`LicenseRef-MITNC-1.1`; see `LICENSE` and `CITATION.cff`)
