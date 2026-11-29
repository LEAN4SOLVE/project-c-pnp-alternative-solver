# Claims ledger for the preserved ASI sheets and answer groups

Generated 2026-11-29T09:25:34Z by Codex (generator by Sonnet, revised by Fable) from `lean/ProjectC.lean` (`claimLedger`) and `ledger/claims_verbatim.tsv`.
Do not edit by hand: re-run `python3 -I tools/build_ledger.py <repo> <utc>` after changing the Lean registry.

## Status totals

| status | count |
|---|---|
| proved | 415 |
| partlyProved | 107 |
| provedRefined | 68 |
| openMatter | 41 |
| receipt | 36 |
| definitionEncoded | 22 |
| refuted | 14 |
| **total entries** | **703** |

Status meanings: `proved` the matter, as encoded, is proved in Lean · `provedRefined` conclusion proved in a refined form; the literal wording has a Lean counterexample (both named) · `refuted` the opposite is proved in Lean (theorem named) · `partlyProved` named components proved; the remainder is OPEN (pending, not judged) · `definitionEncoded` a definition/setting encoded in Lean · `openMatter` no Lean proof yet either way (pending, not judged) · `receipt` an execution record (compile/run), not a Lean proposition.

Rule: nothing is marked against a claim unless a Lean theorem in `lean/ProjectC.lean` proves the counter-statement; the Lean theorem `claimLedger_no_flag_without_lean_proof` checks this at compile time.

## A. The 40 labeled claims (verbatim text from the sheet)

### CLAIM 001 — `proved`

Verbatim (first occurrence, sheet line 4):

````
separating formal Turing-Machine step counts from physical continuous-time/analog-circuit energy dynamics
````

Other occurrences (sheet lines): 21 (REPEAT:2)

Lean: `claim005_time_rescaling`, `claim005_convergence_time_scales_inversely`, `claim005_time_times_stiffness_invariant`, `projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound`

Status note: Proved: continuous time and step count are different resources. Any flow can be run c times faster (time T/c) while time x stiffness is invariant; discrete step counts compose polynomially (thm6).

### CLAIM 002 — `provedRefined`

Verbatim (first occurrence, sheet line 4):

````
Universal Dual-Base Logarithms $\mathcal{L}_{b,c}(X) = (\ln c)\mathcal{S}(b,c)\log_b(X)$
````

Lean: `Lbc`, `Lbc_eq_logb_e`, `claim038_effective_degree_is_logb_N`, `dbUniv`, `s111_claim002_dbUniv_gauge_independent`, `s111_claim002_dbUniv_normal_form`, `s111_kappa_scale`

Status note: Proved: L_{b,c}(X) = log_e(X) for all admissible bases b, c (base invariance), and L_{b,c}(T)/L_{b,c}(N) = log_N(T). Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 002): STRENGTHENED. The universal dual-base operator L_{b,c}(X) = kappa(c) S(b,c) log_b X is proved INDEPENDENT OF BOTH BASES - it is the same function of X in every gauge (b,c) in (1,infinity)^2, with normal form kappa(c) log_c X. So the sheet's word universal is exact, and the 2D gauge manifold of CLAIM 131 has a one-dimensional orbit space for every object built from it.

### CLAIM 003 — `definitionEncoded`

Verbatim (first occurrence, sheet line 8):

````
**Universe I — The Official Clay Millennium Formal Turing-Machine Model (`Discrete Sequential Bit-Op Count` $T_{\text{TM}}(N) \le N^c$):** Where cost is counted purely by the number of discrete sequential state transitions of a deterministic single/multi-tape Turing machine (with finite alphabet $\Sigma = \{0, 1\}$ and zero physical parallelism or continuous-time analog relaxation).
````

Lean: `PolyBounded`, `projectC_thm10_cook_levin_np_complete_polynomial_closure`, `thm10_polynomial_bounds_compose`

Status note: Universe I. Encoded so far: polynomial boundedness of step counts and its closure laws. OPEN: instantiate the Turing-machine model itself from Mathlib.Computability and define P, NP on it.

### CLAIM 004 — `definitionEncoded`

Verbatim (first occurrence, sheet line 9):

````
**Universe II — The Beyond-TM Bare-Silicon / Continuous-Time Physical-Information Construct (`Continuous-Time / Bit-Parallel Wave-Relaxation & Word-RAM SWAR / Uncoupled-Oscillator Dynamics` $T_{\text{phys}}(N) \le N^c$):** Where bits are repurposed not as isolated sequential Turing tape cells, but as **coupled phase/spin registers, 64-bit/512-bit SWAR (SIMD Within A Register) Galois-field wave-fronts, and continuous-time dissipative dynamical systems ($\dot{x} = -\nabla V_{\text{SAT}}(x, a)$, Memcomputing / Oscillator Ising / Holographic Belief Propagation)** where **TIME $t \in \mathbb{R}_{\ge 0}$ and physical circuit topology do the constraint propagation simultaneously**!
````

Lean: `ClauseSystem.force`, `memExp`, `memBounded`, `swarFormulaUnsat`, `claim005_time_rescaling`

Status note: Universe II. Encoded: the continuous-time vector field (force + both memory laws) for all N, M, and the SWAR word model. OPEN: a formal cost measure and complexity class for Universe II.

### CLAIM 005 — `partlyProved`

Verbatim (first occurrence, sheet line 12):

````
the **Exact Boundary Where Universe II Splits from Universe I** (the **Precision / Stiffness / Dynamic-Range Barrier**: whether the required bit-precision $B(N)$ and condition number $\kappa(N)$ of simulating the continuous-time physical solver on a standard TM grows polynomially $O(N^c)$—which would prove **true Clay $P = NP$!**—or exponentially $O(2^{\alpha N})$ at the planted/random $k$-SAT phase transition $\alpha_c \approx 4.267$)
````

Lean: `claim005_time_times_stiffness_invariant`, `claim028_euler_global_error_bound`, `claim028_polynomial_amplification_when_LT_logarithmic`, `claim031_primal_field_jointly_lipschitz`, `projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound`, `claim028_step_exponent`

Status note: Proved: the boundary quantity is L*T (time x stiffness, rescaling-invariant); Euler error amplification is at most e^{LT}; it is polynomial when L*T <= c*log_e(N); polynomial step counts give polynomial TM cost. OPEN: whether B(N), kappa(N) are polynomial or exponential at the transition density.

### CLAIM 006 — `openMatter`

Verbatim (first occurrence, sheet line 13):

````
the **Complete Proof Paths for Both Outcomes ($P \neq NP$ and $P = NP$)** down to their exact barriers (Relativization, Razborov-Rudich Natural Proofs, Aaronson-Wigderson Algebrization, and Mulmuley-Sohoni Geometric Complexity Theory)
````

Lean: — (none yet)

Status note: OPEN: the four barrier theorems (relativization, natural proofs, algebrization, GCT) and the two proof paths are not yet formalised here; no Lean proof either way.

### CLAIM 007 — `partlyProved`

Verbatim (first occurrence, sheet line 14):

````
the **Optimal Native Bitwise NP-Complete Problem Basis (`3-SAT / XORSAT-Coupled Cubic Boolean Systems over GF(2) & Subset-Sum Bit-Convolutions`)**
````

Lean: `claim007_xorsat_solutions_closed_under_triple_sum`, `claim007_3sat_solutions_not_closed_under_triple_sum`, `claim007_xorsat_solution_count_is_power_of_two`, `claim007_single_3sat_clause_has_seven_solutions`, `xorsatSolutionsEquivKernel`, `circuitSat_iff_cnfSat`, `circuitCnf_size`

Status note: Proved (all sizes): XOR-SAT solution sets are affine over GF(2) with exactly 2^d solutions; 3-SAT solution sets are not affine (explicit clause, 7 solutions). OPEN: NP-completeness of 3-SAT / Subset-Sum in Lean, and optimality of the basis. UPDATE (Fable): the combinatorial half of Cook-Levin is now PROVED - Circuit-SAT reduces to 3-SAT exactly, in linear size, with every clause of width at most 3 (circuitSat_iff_cnfSat). OPEN: the machine half (a TM2 running in T(N) steps is simulated by a circuit of size O(T(N)^2)) and optimality of the basis.

### CLAIM 008 — `partlyProved`

Verbatim (first occurrence, sheet line 35):

````
a better representation of transition of information as transformed across states WITH TIME, where standard TM can SIMULATE it
````

Lean: `claim028_euler_global_error_bound`, `claim030_euler_orbit_bounded_forever`, `claim033_any_trajectory_decoder_sound`

Status note: Proved: a discrete machine can simulate the flow with error at most e^{LT}(e0 + T*tau), keeps the memory bounded at every step, and decodes a verified solution from any trajectory. OPEN: 'better representation' as a formal statement.

### CLAIM 009 — `proved`

Verbatim (first occurrence, sheet line 38):

````
In a standard Turing Machine (or standard CDCL SAT solver like MiniSat/CaDiCaL), a bit $x_i \in \{0, 1\}$ is a **dead, static boolean switch**. To check if an assignment works, the CPU guesses $x_1 = 1$, branches down a binary tree of size $2^N$, hits a conflict, and backtracks one dead branch at a time.
````

Lean: `claim009_assignment_space_card`, `Cnf.decidableSatisfiable`, `dpll_correct`, `dpll_nodes_bound`, `dpll_unsat_returns_false`, `rounding_to_vertex`

Status note: Proved: the assignment space has exactly 2^N points; satisfiability is decidable by searching it; and the
    branching side is now a Lean program (dpll: depth-first search with conflict pruning) proved correct for every
    3-CNF (dpll_correct) with at most 2^(n+1) - 1 tree nodes (dpll_nodes_bound). Unit propagation and clause learning
    only prune this tree and are not separately modelled. Fable 2026-11-29T05:10:00Z (§115, Sheet 003 CLAIM 009
    repeat): the sheet's reason local search sticks - it moves only on the discrete corners - is complemented here by
    the interior fact: inside the box the potential is harmonic, so there is no interior local minimum to stick in at
    all, and every box point rounds to a corner without raising the energy.

### CLAIM 010 — `partlyProved`

Verbatim (first occurrence, sheet line 40):

````
in physical reality, information does not transition as isolated discrete guesses—it transitions **continuously across states WITH TIME $t$ under a potential field where all constraints pull on all variables SIMULTANEOUSLY**, and where **trapped trajectories dynamically inflate their own escape potential (Instantonic Memory)**!
````

Lean: `ClauseSystem.force`, `claim017_memory_dominance_forces_flip`, `claim017_exponential_memory_exceeds_any_level`, `claim017_trap_released_by_memory_dominance`

Status note: Proved: the force on each spin is the simultaneous sum over all clauses; a trapped (violated) clause inflates its memory past any level in finite time and then drives its spins to flip. OPEN: the physical-reality statement.

### CLAIM 011 — `definitionEncoded`

Verbatim (first occurrence, sheet line 44):

````
Let an arbitrary $NP$-Complete instance be given in our **Native Bitwise Canonical Form: Cubic Boolean / 3-SAT System** with $N$ variables $x = (x_1, \dots, x_N) \in [-1, +1]^N$ (where $+1 = \text{True}, -1 = \text{False}$) and $M = O(N)$ clauses $C_1, \dots, C_M$, where clause $m$ has polarity vector $q_{m, i} \in \{-1, 0, +1\}$ (with $\sum_{i=1}^N |q_{m,i}| = 3$).
````

Lean: `ClauseSystem`, `ClauseSystem.WellFormed`, `Formula3`, `Cnf`, `Formula3.toSystem`, `Formula3.satisfiable_iff_vertex`

Status note: Encoded: ClauseSystem N M (real spins, polarities), Boolean forms Cnf / Formula3, and the translation Formula3 -> ClauseSystem; proved: Boolean satisfiability = spin-vertex satisfiability. M = O(N) is a parameter choice.

### CLAIM 012 — `proved`

Verbatim (first occurrence, sheet line 46):

````
In continuous time $t \in \mathbb{R}_{\ge 0}$, define the **Clause-Violation Energy** of clause $m$:
$$\mathcal{C}_m(x) := \frac{1}{2} \min_{i \,:\, q_{m,i} \neq 0} \big(1 - q_{m,i} x_i\big) \in [0, 1] \qquad \text{or smooth product: } \quad \widetilde{\mathcal{C}}_m(x) := \prod_{k=1}^3 \frac{1 - q_{m, i_k} x_{i_k}}{2} \in [0, 1]$$
````

Other occurrences (sheet lines): 119 (REPEAT:2)

Lean: `clauseEnergyProd`, `clauseEnergyMin`, `projectC_thm1_genuine_energy_in_unit_interval`, `claim012_energyMin_in_unit_interval`, `claim012_prod_zero_iff_min_zero`, `ClauseSystem.clauseEnergy_nonneg_of_inBox`

Status note: Proved: both energy forms lie in [0,1] on the box with +-1 polarities and vanish together.

### CLAIM 013 — `proved`

Verbatim (first occurrence, sheet line 49):

````
$$\widetilde{\mathcal{C}}_m(x) = 0 \quad \iff \quad \text{at least one literal } q_{m, i_k} x_{i_k} = +1 \quad (\text{Clause } m \text{ is SATISFIED!})$$
````

Other occurrences (sheet lines): 120 (REPEAT:2)

Lean: `claim013_prod_zero_iff_literal_satisfied`, `claim013_min_zero_iff_literal_satisfied`, `projectC_thm2_clause_energy_zero_iff_literal_satisfied`

Status note: Proved, both forms.

### CLAIM 014 — `proved`

Verbatim (first occurrence, sheet line 50):

````
$$\widetilde{\mathcal{C}}_m(x) = 1 \quad \iff \quad \text{all three literals } q_{m, i_k} x_{i_k} = -1 \quad (\text{Clause } m \text{ is VIOLATED!})$$
````

Lean: `claim014_prod_eq_one_iff_all_literals_false`

Status note: Proved on the box with +-1 polarities.

### CLAIM 015 — `proved`

Verbatim (first occurrence, sheet line 53):

````
Naive gradient descent $\dot{x}_i = -\frac{\partial}{\partial x_i}\sum_{m=1}^M \widetilde{\mathcal{C}}_m(x)$ gets stuck in **non-solution local minima** where $\sum_m \nabla \widetilde{\mathcal{C}}_m(x) = 0$ even though some $\widetilde{\mathcal{C}}_m(x) > 0$ (frustrated saddle points!).
````

Lean: `claim015_strict_nonsolution_local_minimum`, `claim015_local_minimum_is_strict`, `claim015_trap_vertex_energy`, `claim015_trap_instance_satisfiable`, `claim015_frustrated_critical_nonsolution_point`

Status note: Proved in full: an explicit SATISFIABLE instance whose all-false vertex is a strict local minimum of the naive energy with value 1 (energy >= 1 + sum(1+x_i)/8 on a whole neighbourhood); plus Sonnet's frustrated critical point.

### CLAIM 016 — `proved`

Verbatim (first occurrence, sheet line 56):

````
adjoining **$M$ Continuous-Time Dual Lagrange-Memory Multipliers $a = (a_1, \dots, a_M) \in [1, \infty)^M$** (one slow-time memory weight per clause) evolving under the coupled **Primal-Dual Wave-Memory Equations**:
$$\boxed{\begin{aligned}
\frac{d x_i}{dt} &= -\sum_{m=1}^M a_m(t) \cdot \frac{\partial \widetilde{\mathcal{C}}_m(x)}{\partial x_i} \;=\; \frac{1}{2}\sum_{m \ni i} a_m(t) \cdot q_{m,i} \prod_{\substack{k \in C_m \\ k \neq i}} \left(\frac{1 - q_{m,k} x_k}{2}\right) \\
\frac{d a_m}{dt} &= \gamma \cdot a_m(t) \cdot \Big(\widetilde{\mathcal{C}}_m\big(x(t)\big) - \delta_{\text{decay}}\Big)
\end{aligned}}$$
````

Lean: `forceOnFirst`, `ClauseSystem.force`, `memExp`, `claim016_hasDerivAt_clauseEnergy_first`, `claim016_force_eq_neg_weighted_gradient`, `claim019_exp_memory_has_no_stationary_satisfied_vertex`

Status note: Proved: the boxed force formula is exactly minus the memory-weighted gradient of the clause energies. The system is encoded for all N, M. Note (Lean): at a satisfied clause the exponential law has a' < 0, so memory relaxes toward the floor a = 1.

### CLAIM 017 — `proved`

Verbatim (first occurrence, sheet line 64):

````
Whenever clause $m$ is violated ($\widetilde{\mathcal{C}}_m(x) \ge \frac{1}{8} > \delta_{\text{decay}}$), its memory multiplier $a_m(t)$ grows exponentially ($\dot{a}_m = \gamma a_m (\widetilde{\mathcal{C}}_m - \delta) > 0$) until $a_m(t)$ dominates all competing clauses sharing variables with $C_m$ and **physically forces one of the 3 variables in $C_m$ to flip sign**!
````

Lean: `claim017_sign_violated_clause_energy_ge_eighth`, `claim017_memory_growth_when_sign_violated`, `claim017_memory_dominance_forces_flip`, `claim017_exponential_memory_exceeds_any_level`, `claim017_trap_force_formula`, `claim017_trap_released_by_memory_dominance`

Status note: Proved for all N, M: a sign-violated clause has energy >= 1/8 > delta so its memory grows; exponential memory exceeds any level in finite time; once it exceeds 3x the total competing weight, the force on each of its three spins points strictly inward (drives a flip).

### CLAIM 018 — `provedRefined`

Verbatim (first occurrence, sheet line 65):

````
Once all clauses are satisfied ($\widetilde{\mathcal{C}}_m(x^*) = 0$ for all $m = 1, \dots, M$), the primal gradient $\frac{\partial \widetilde{\mathcal{C}}_m(x^*)}{\partial x_i} = 0$ vanishes **for every $m$ individually**, so **$\dot{x}_i = 0$ holds at $x^*$ for ANY values of the memory weights $a_m$**!
````

Other occurrences (sheet lines): 121 (REPEAT:2)

Lean: `claim019_solution_vertex_force_outward`, `claim018_corrected_force_pushes_outward`, `projectC_thm3_satisfied_clause_exerts_zero_transverse_force_for_all_memory_weights`, `claim018_false_as_stated_counterexample`

Status note: Conclusion proved for all N, M and ALL memory weights a >= 0: at a satisfying vertex every force component is zero or points outward, so x* is stationary for the box-confined flow. The literal wording 'gradient vanishes for every m individually' has a Lean counterexample (clause satisfied only through x_i has force 1/2 on x_i), hence the refined form.

### CLAIM 019 — `provedRefined`

Verbatim (first occurrence, sheet line 67):

````
$$\boxed{x^* \in \{-1, +1\}^N \text{ is a stable attractor of } \mathcal{D}_{\text{Wave}} \quad \iff \quad \forall m \in \{1,\dots,M\}, \;\; \widetilde{\mathcal{C}}_m(x^*) = 0 \quad (\text{True 3-SAT Solution!})}$$
````

Lean: `claim019_satisfiable_iff_memory_quiescent_state_exists`, `claim019_memory_quiescent_state_decodes_to_solution`, `claim019_solution_is_rest_point_of_confined_system`, `claim019_unsat_instance_memory_never_rests`, `ClauseSystem.augmented_potential_drift_identity`, `ClauseSystem.coupled_step_descent`, `momentum_step_raises_energy`, `claim019_core_zero_energy_iff_all_clauses_sat`, `claim019_exact_symmetric_trajectory`, `astra_endpoint_satisfies`, `satisfying_vertex_fails_local_attraction`, `astraEdge_constant_ode`, `astraEdge_unit_memory_ode`, `astraEdge_constant_no_real_time_attraction`

Status note: The exact rest/decoding statements above hold. A positive distinct clause has a neutral edge of rest states arbitrarily near the satisfying positive vertex, with constant real-time phase and unit bounded memory. Point attraction fails even with every variable active. Set attraction and generic-start 032 remain separate.

### CLAIM 020 — `openMatter`

Verbatim (first occurrence, sheet line 74):

````
a standard solver uses a 64-bit register `u64` to store **one single boolean variable or one integer pointer**, executing 1 bit of logic per 64-bit ALU cycle!
````

Lean: — (none yet)

Status note: OPEN: register-usage statement about conventional solvers; no formal model of them here yet.

### CLAIM 021 — `proved`

Verbatim (first occurrence, sheet line 77):

````
Each variable $i \in \{1, \dots, N\}$ is represented by a `u64` word `x_bits[i]`, where **bit $b \in \{0, \dots, 63\}$ of `x_bits[i]` is the state of variable $x_i$ in parallel universe/trajectory $b$**!
````

Lean: `swar_polarity_lane`, `claim022_swar_formula_lane_semantics`

Status note: Proved: 64 trajectories live in the 64 lanes of one word; polarity by XOR mask; lane semantics exact.

### CLAIM 022 — `partlyProved`

Verbatim (first occurrence, sheet line 78):

````
When we evaluate a 3-SAT clause $(l_1 \lor l_2 \lor l_3)$ across **all 64 parallel trajectories simultaneously**:
  ```rust
  let unsat_mask: u64 = ~(lit1_word | lit2_word | lit3_word);
  ```
  **ONE single bitwise `OR` + `NOT` instruction (`2 CPU clock cycles`) evaluates clause $m$ across 64 independent trajectories simultaneously!**
````

Other occurrences (sheet lines): 369 (REPEAT:2)

Lean: `swar_clause_unsat_lane_semantics`, `swar_polarity_lane`, `swar_foldl_lane`, `claim022_swar_formula_lane_semantics`, `clause_violation_is_one_ternlog`

Status note: Proved: one NOT-of-ORs evaluates a clause in all 64 lanes exactly, and one pass over a clause list checks 64 assignments exactly (formula level, any length). OPEN: the hardware cycle count (not a Lean matter yet).

### CLAIM 023 — `partlyProved`

Verbatim (first occurrence, sheet line 84):

````
By quantizing the continuous phase $x_i(t) \in [-Q, +Q]$ into signed 16-bit/32-bit fixed-point integers (`i32`) where the sign bit (`x_phase[i] >> 31`) is the instantaneous boolean assignment and the magnitude $|x_i(t)|$ is the **capacitive charge / momentum** required to flip the bit, a variable only flips when integrated Lagrange memory pressure crosses zero ($x_i(t)$ changes sign)—**emulating an analog RC-memristor crossbar directly inside the integer ALU cache (L1d < 4KB) with zero heap allocations and zero branch-prediction misses!**
````

Lean: `claim039_phase_register_range`, `claim039_memory_register_invariant`, `register_payload_fits_four_KiB_iff`, `register_payload_exceeds_four_KiB`

Status note: The four live i32 buffers alone occupy 4*(3*n+m) payload bytes. At 342 variables even their aggregate payload exceeds 4 KiB. This refutes universal whole-buffer residency under that budget. Actual cache traffic, per-tick allocation, and branch misses need separate evidence.

### CLAIM 024 — `proved`

Verbatim (first occurrence, sheet line 90):

````
the **Turing-Machine Simulation of $\mathcal{D}_{\text{Wave}}$** reduces the entire Clay Millennium $P$ vs. $NP$ problem to **One Exact Analytic/Spectral Inequality on the Trajectory Stiffness $\Lambda_{\max}(N)$**
````

Lean: `claim024_energy_threshold_equivalent`, `claim024_decider_transfers`, `headline_gap_one`, `headline_satisfiable_iff_energy_below_eighth`, `claim033_satisfiable_iff_energy_dips_below_eighth`, `greedy_decodes_low_energy`, `claim028_C1_and_C2_give_polynomial_total_cost`

Status note: Proved BOTH ways (all n, m, distinct): satisfiability of a 3-CNF and the energy-threshold problem EnergyBelowOne are the same problem - each reduces to the other with no overhead, a decider for either decides the other (claim024_decider_transfers), and the reduction is constructive (greedy_decodes_low_energy returns the satisfying vertex). The 1/8 and the 1 thresholds are both available.

### CLAIM 025 — `partlyProved`

Verbatim (first occurrence, sheet line 95):

````
A continuous-time dynamical system $\dot{y} = F(y)$ with polynomial right-hand side $F$ reaching an attractor ball $B(y^*, \frac{1}{4})$ of radius $\varepsilon_0 = \frac{1}{4}$ in continuous time $T_{\text{conv}}(N)$ can be simulated on a standard deterministic Turing Machine in **worst-case polynomial time $T_{\text{TM}}(N) \le O(N^c)$** **IF AND ONLY IF**:
````

Lean: `claim028_discrete_gronwall`, `claim028_euler_global_error_bound`, `claim036_ode_step_count_polynomial`

Status note: Proved: discrete Gronwall inequality and the Euler global error bound e^{LT}(e0 + T*tau); step-count arithmetic. OPEN: the full Bournez-Graca-Pouly equivalence (not yet formalised).

### CLAIM 026 — `definitionEncoded`

Verbatim (first occurrence, sheet line 96):

````
$T_{\text{conv}}(N) \le C_1 \cdot N^{c_1}$
````

Lean: `PolyBounded`, `PolyBounded.mul`, `PolyBounded.add`, `PolyBounded.pow`

Status note: Condition C1 encoded as PolyBounded; closure under +, x, powers proved.

### CLAIM 027 — `definitionEncoded`

Verbatim (first occurrence, sheet line 97):

````
The maximum Lipschitz / Jacobian norm along the trajectory satisfies:
     $$L_{\max}(N) := \sup_{t \in [0, T_{\text{conv}}(N)]} \big(\|y(t)\|_\infty + \|DF(y(t))\|_\infty\big) \le C_2 \cdot N^{c_2} \qquad \big(\text{or } \mathcal{L}_{b,c}(L_{\max}(N)) \le c_2 \cdot \mathcal{L}_{b,c}(N)\big)!$$
````

Other occurrences (sheet lines): 103 (REPEAT:2)

Lean: `PolyBounded`, `claim031_primal_field_jointly_lipschitz`, `claim031_memory_field_lipschitz`

Status note: Condition C2 encoded as PolyBounded; for this system the Lipschitz constants are proved: 3*M*A (primal), gamma(3/2+delta) (memory).

### CLAIM 028 — `proved`

Verbatim (first occurrence, sheet line 99):

````
when $\|DF(y(t))\| \le O(N^{c_2})$ and $T_{\text{conv}}(N) \le O(N^{c_1})$, choosing discrete step size $\Delta t := \Theta\big(N^{-(c_1 + 2 c_2)}\big)$ and bit-precision $B(N) := O\big(\mathcal{L}_{b,c}(N)\big)$ bits per variable guarantees by Gronwall’s Inequality only **polynomial error growth** along the trajectory, requiring only:
   $$K_{\text{steps}}(N) = \frac{T_{\text{conv}}(N)}{\Delta t} = O\big(N^{2 c_1 + 2 c_2}\big) \text{ discrete Turing steps, each of bit-cost } O\big(M \cdot \mathcal{L}_{b,c}(N)^2\big) \implies \boxed{T_{\text{TM}}(N) = O\big(N^{2c_1 + 2c_2 + 2}\big) \in P!}$$
````

Lean: `claim028_step_exponent`, `claim028_euler_global_error_bound`, `claim028_polynomial_amplification_when_LT_logarithmic`, `claim039_fixed_point_error_bound`, `claim028_bits_suffice`, `claim028_bits_dual_base`, `claim028_bits_polylog`, `claim051_register_width_log_bound`

Status note: Proved (conditional form of the sheet: C1 and C2 given): step exponent 2c1+2c2+2; Euler error <= e^{LT}(e0 + T*tau); amplification polynomial when LT <= c*log_e N; fixed-point rounding is a per-step perturbation (claim039_fixed_point_error_bound); ceil(log_2(n/eps)) fractional bits suffice (claim028_bits_suffice), stated in every dual base (claim028_bits_dual_base) and <= ceil((a+b) log_2 N) when n <= N^a and 1/eps <= N^b (claim028_bits_polylog); integer-part range needs O(log_2 N) bits (claim051).

### CLAIM 029 — `proved`

Verbatim (first occurrence, sheet line 104):

````
If you use the naive exponential memory equation $\dot{a}_m = \gamma a_m (\widetilde{\mathcal{C}}_m - \delta)$, then when the trajectory passes through a deep frustrated bottleneck of a hard 3-SAT instance, $a_m(t)$ can grow as $\exp(\gamma t)$, which if $t \sim N$ makes $a_m(t) \sim e^{\gamma N}$ (**exponential stiffness $L_{\max}(N) \sim e^{\gamma N}$**, requiring $\Delta t \sim e^{-\gamma N}$ and thus $O(e^{\gamma N})$ Turing steps!).
````

Lean: `claim029_exp_memory_closed_form`, `claim029_ode_solution_two_sided_exponential_bounds`, `claim029_exp_superpolynomial`

Status note: Proved for true ODE solutions: a(0)e^{-gamma*delta*t} <= a(t) <= a(0)e^{gamma(1-delta)t}, upper bound attained when C = 1; e^{gamma*kappa*N} exceeds every polynomial.

### CLAIM 030 — `proved`

Verbatim (first occurrence, sheet line 106):

````
**Bounded-Gain Polynomial / Projective-Normalized Symplectic Memory**:
  $$\frac{d a_m}{dt} = \gamma \big(\widetilde{\mathcal{C}}_m(x) - \delta \cdot (a_m - 1)\big), \qquad a_m(t) \in \left[1, \, 1 + \frac{1}{\delta}\right] \subset [1, \, N^2]!$$
````

Lean: `claim030_ode_solution_stays_in_interval`, `claim030_euler_step_preserves_interval`, `claim030_euler_orbit_bounded_forever`, `claim030_interval_inside_one_to_N_sq`, `claim030_bounded_memory_invariant_interval`, `projectC_thm5_bounded_memory_clamp_prevents_exponential_stiffness_blowup`, `claim030_ceiling_zero_drift_when_violated`

Status note: Proved: every true solution of the bounded law starting in [1, 1+1/delta] stays there for all t >= 0; every Euler orbit with h*gamma*delta <= 1 stays there for all steps; the interval lies in [1, N^2] iff delta >= 1/(N^2-1). (Lean fact: drift is exactly 0 at the ceiling when C = 1.)

### CLAIM 031 — `proved`

Verbatim (first occurrence, sheet line 108):

````
When $a_m(t)$ is **strictly bounded inside $[1, N^2]$**, the Jacobian stiffness $\|DF(x, a)\|_\infty \le 3 M N^2 = O(N^3)$ is **100% GUARANTEED TO BE POLYNOMIAL ($\Delta t = \Theta(N^{-4})$ is ALWAYS polynomial!)**!
````

Lean: `claim031_force_lipschitz`, `claim031_force_lipschitz_three_M_N_sq`, `claim031_force_lipschitz_in_memory`, `claim031_primal_field_jointly_lipschitz`, `claim031_clause_energy_lipschitz`, `claim031_memory_field_lipschitz`, `claim031_polynomial_stiffness_arithmetic`

Status note: Proved for all N, M (Lipschitz form of the Jacobian bound, sup norm): primal field constant <= 3*M*A, i.e. 3*M*N^2 for memories in [1, N^2]; memory field constant gamma(3/2+delta). Stiffness is polynomial.

### CLAIM 032 — `refuted`

Verbatim (first occurrence, sheet line 110):

````
$$\boxed{\text{Under Bounded-Stiffness Memory } a_m(t) \in [1, N^2], \text{ does the Lyapunov escape time } T_{\text{conv}}(N) \text{ remain } \le O(N^{c_1}) \text{ on all satisfiable 3-SAT instances?}}$$
````

Other occurrences (sheet lines): 663 (REPEAT:2)

Lean: `headline_satisfiable_iff_energy_below_eighth`, `headline_satisfiable_iff_memory_quiescent`, `ClauseSystem.coupled_reaches_near_stationarity`, `ClauseSystem.coupled_total_movement_bound`, `ClauseSystem.coupled_step_descent`, `balanced_obstruction_is_null`, `naive_flow_reaches_near_stationarity`, `shield_refutes_half_volume`, `flow_conjecture_implies_bounded_horizon_criterion`, `claim030_ode_solution_stays_in_interval`, `decodable_basin_has_positive_volume`, `volume_solutionBasin`, `shield_dimension_schedule_obstruction`, `shield_unique_support_half_failure`

Status note: For the encoded fixed parameters, a satisfiable exact-width-three formula with unique unordered supports has eventual success volume below half. Disjoint invariant bad boxes already defeat unlimited time. Dimension-only schedules also fail if clause multiplicity is allowed. GPT Astra · 2026-11-25T05:40:47Z.

### CLAIM 033 — `partlyProved`

Verbatim (first occurrence, sheet line 111):

````
If YES ($T_{\text{conv}}(N) \le O(N^{c_1})$ with $a_m \in [1, N^2]$): Then by Theorem `projectC_thm6` below, **Euler discretization with $\Delta t = N^{-(c_1+4)}$ runs in deterministic polynomial time $O(N^{2c_1 + 6})$ on a standard Turing Machine $\implies P = NP$!**
````

Lean: `headline_decoded_assignment_satisfies`, `headline_unsat_energy_gap`, `claim033_total_cost_exponent`, `claim033_any_trajectory_decoder_sound`, `claim033_energy_below_eighth_decodes_to_solution`, `claim033_unsat_instance_energy_gap`, `claim033_conditional_decider`, `thm11_self_reduction_constructs_witness`, `eureka_gap_one`, `headline_gap_one`, `rounding_to_vertex`, `open_matter_033_flow_convergence_implies_PequalsNP`

Status note: The original formal implication follows from its false antecedent. Sound decoding and generic cost composition survive. A uniform simulator, start selection and completeness for an alternative solver remain open. GPT Astra · 2026-11-25T05:40:47Z.

### CLAIM 034 — `openMatter`

Verbatim (first occurrence, sheet line 112):

````
If NO (adversarial 1-RSB / expander 3-SAT instances force $T_{\text{conv}}(N) \ge 2^{\Omega(N)}$ whenever $a_m(t) \le N^k$): Then any polynomial-stiffness continuous-time flow is trapped for exponential time by the **Cheeger / Conductance Bottleneck of the Satisfiability Hypergraph**, which feeds directly into **Proof Path $P \neq NP$-1 (Tropical / SoS / Cohomological Circuit Lower Bounds)**!
````

Lean: — (none yet)

Status note: OPEN: exponential trapping on expander / 1-RSB instances and its link to circuit lower bounds; no Lean proof either way yet.

### CLAIM 035 — `proved`

Verbatim (first occurrence, sheet line 122):

````
Why Every Non-Solution Boolean Vertex Has $\sum_m \widetilde{\mathcal{C}}_m(x) \ge 1$, Forcing Strict Positive Memory Growth $\dot{a}_m > 0$ (`projectC_thm4`)
````

Lean: `claim035_vertex_energy_counts_violated_clauses`, `claim035_nonsolution_vertex_energy_ge_one`, `projectC_thm4_violated_clause_forces_strict_memory_inflation_destabilizing_traps`

Status note: Proved for all N, M, sharpened: at every Boolean vertex the total energy EQUALS the number of violated clauses (so >= 1 at every non-solution vertex), and the violated clause's memory grows strictly.

### CLAIM 036 — `proved`

Verbatim (first occurrence, sheet line 123):

````
The Exact **Polynomial-Stiffness ODE-to-Turing-Machine Simulation Complexity Theorem**: $T_{\text{conv}}(N) \le N^{c_1} \land \Delta t^{-1} \le N^{c_2} \implies K_{\text{steps}}(N) \le N^{c_1 + c_2} \in P$ (`projectC_thm5` & `projectC_thm6`)
````

Lean: `claim036_ode_step_count_polynomial`, `projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound`, `claim028_C1_and_C2_give_polynomial_total_cost`

Status note: Proved (step-count theorem is sheet theorem 6).

### CLAIM 037 — `proved`

Verbatim (first occurrence, sheet line 124):

````
The **64-Way SWAR Bit-Parallel Speedup Identity** (`projectC_thm7`)
````

Lean: `projectC_thm7_bare_metal_swar_64bit_register_parallel_divisor`, `claim037_swar_accounting_identity`, `claim022_swar_formula_lane_semantics`

Status note: Proved: 64*m*M/64 = m*M, and the 64-lane pass is semantically exact.

### CLAIM 038 — `provedRefined`

Verbatim (first occurrence, sheet line 125):

````
Universal Dual-Base Logarithm $\mathcal{L}_{b,c}$ Complexity-Exponent Scaling Invariance $\frac{\mathcal{L}_{b,c}(T(N))}{\mathcal{L}_{b,c}(N)} = \frac{\ln T(N)}{\ln N} \le c$ (`projectC_thm8`–`projectC_thm12`)
````

Other occurrences (sheet lines): 371 (REPEAT:2), 663 (REPEAT:3)

Lean: `projectC_thm8_dual_base_log_polynomial_degree_ratio_invariance`, `logb_ratio_base_independent`, `degree_le_iff_logb_ratio_le`, `claim038_effective_degree_is_logb_N`, `projectC_thm9_convergent_exponent_uniform_finite_ceiling`, `projectC_thm12_master_foundation_capstone`, `s111_claim038_degree_invariant`, `s111_claim142_degree_invariant_under_radix`

Status note: Proved: degree ratio is base-invariant, equals log_N(T), and T <= N^d iff ratio <= d. Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 038): the dual-base complexity degree is proved invariant across the whole 2D manifold AND under every radix upgrade b -> b^alpha with alpha nonzero.

### CLAIM 039 — `provedRefined`

Verbatim (first occurrence, sheet line 370):

````
Implements our exact ODE system from Part II (`projectC_thm2`–`projectC_thm5`) using cache-locked fixed-point integer phase registers (`x_phase[i] ∈ [-4096, +4096]`) and bounded Lagrange clause memory (`a_mem[m] ∈ [256, 16384]`), where time $t$ continuously integrates clause pressure until the sign-bit wave-front locks onto the satisfying assignment!
````

Lean: `rustPhaseUpdate`, `rustMemInflate`, `rustMemRelax`, `claim039_phase_register_range`, `claim039_memory_register_invariant`, `claim039_memory_dynamic_range`, `claim030_euler_orbit_bounded_forever`, `claim039_fixed_point_error_bound`, `claim028_bits_polylog`, `astraB_cancel_real_force`, `astraB_cancel_rust_tick`, `astraB_rust_real_tick_mismatch`, `astraB_seed4128_initializes`, `astraB_seed4128_first_tick`, `astraB_euler_local_remainder`

Status note: Sheet 001 literal exact-field identification has a certified counterexample. On two distinct-width-three clauses and a valid stored state the mathematical first coordinate stays at 1 for every step size and common weight. The actual gated Rust tick reaches 3/4. The register invariants and bounded-perturbation theorem above hold for their stated models. From the public initial seed 4128 the first Rust tick has a phase discrepancy of 125/512 against the exact-field Euler component for every step size. A uniform approximation or hit-transfer theorem remains open.

### CLAIM 040 — `partlyProved`

Verbatim (first occurrence, sheet line 371):

````
$\alpha = M/N = 4.267$, right at the critical phase-transition ridge!
````

Lean: `claim040_first_moment_bound`, `claim040_satisfiable_fraction_bound`, `claim040_density_5_2_satisfiable_fraction_decays`, `claim040_planted_formula_satisfiable`, `claim040_planted_sample_space_card`, `Clause3.card_violated`

Status note: Proved for all n, m: #satisfiable <= 2^n (7n^3)^m of (8n^3)^m; at density 5.2 the satisfiable fraction decays like rho^t, rho = 32*7^26/8^26 < 1; planted instances are satisfiable and number (7n^3)^m. OPEN: the threshold value 4.267 itself. Receipt (Sonnet, rustc 1.97, 30 seeds, budget 20k): solved N=16:30/30, 24:28, 32:23, 48:24, 64:19, 96:18, 128:15.

## A2. ASI NP Sheet 002 — the labeled claims 41–72 (verbatim text from preserved/ASI_NP_Sheet_002.md)

### CLAIM 041 — `partlyProved`

Verbatim (first occurrence, sheet-002 line 8):

````
**any physical bare-silicon circuit, continuous-time bit-wave relaxation, or custom Rust unikernel state-transition architecture that operates with finite energy, finite spatial density, and bounded signal-to-noise precision is 100% simulable in polynomial time by a standard Turing Machine (the Strong Church-Turing-Deutsch Physical Thesis)**!
````

Other occurrences (sheet-002 lines): 1022 (REPEAT:2)

Lean: `claim028_euler_global_error_bound`, `claim030_euler_orbit_bounded_forever`, `claim051_register_width_log_bound`, `claim050_momentum_cubic_range`, `one_univ_pnp_thm13_standard_turing_machine_polynomial_simulation_of_bitwave`

Status note: One-universe principle. Proved: the discrete-simulation ingredients (global Euler error e^{LT}, bounded orbit, registers of width O(log_2 N), momentum range N^3, composition of polynomial tick/step/cost bounds). The physical premise (finite energy/density/SNR) is a statement about hardware, not a Lean proposition; the polynomial-escape premise is OPEN MATTER 065.

### CLAIM 042 — `partlyProved`

Verbatim (first occurrence, sheet-002 line 9):

````
if a standard Turing Machine can simulate that bare-silicon time-evolving bit construct in $O(N^c)$ operations across all worst-case instances as $N \to \infty$ (with $c(N) \le c_{\max} < \infty$), then **Clay $P = NP$ is literally TRUE in our one and only universe!** And if no such polynomial-precision, polynomial-time trajectory exists across worst-case adversarial thresholds, then **Clay $P \neq NP$ is literally TRUE in our one and only universe!**
````

Lean: `PequalsNP`, `open_matter_033_flow_convergence_implies_PequalsNP`, `keystoneEighth_implies_032`, `shield_refutes_eighth`, `shield_implication_vacuous`

Status note: The implication from the specific fixed-flow premise follows by contradiction. A constructive polynomial-time machine simulation of the proposed hybrid and its completeness remain open. GPT Astra · 2026-11-25T05:40:47Z.

### CLAIM 043 — `definitionEncoded`

Verbatim (first occurrence, sheet-002 line 22):

````
$$\boxed{\text{Does there exist a fixed finite constant } c_{\max} < \infty \text{ and a deterministic algorithm } \mathcal{A} \text{ such that for EVERY } N \ge 1 \text{ and EVERY 3-SAT instance } \Phi \text{ of size } N, \;\; \mathcal{A}(\Phi) \text{ correctly decides satisfiability in } T(\Phi) \le C \cdot N^{c(N)} \text{ bit operations with } c(N) \le c_{\max}?}$$
````

Lean: `PequalsNP`, `P_vs_NP_exactly_one_holds`, `one_univ_pnp_thm15_one_universe_excluded_middle_dichotomy`, `satDecider_correct`

Status note: The boxed question is the formal proposition PequalsNP (Turing.TM2 polynomial-time classes); the dichotomy 'uniform exponent exists OR every degree fails' is proved for every worst-case function (thm15); a computable Bool decider agreeing with satisfiability exists (satDecider_correct). The question itself is OPEN.

### CLAIM 044 — `partlyProved`

Verbatim (first occurrence, sheet-002 line 31):

````
In the naive Boolean search tree $\{0, 1\}^N$, 3-XORSAT has the **exact same shattered 1-RSB solution clusters, the exact same expansion, and the exact same exponential DPLL/CDCL backtracking lower bounds ($2^{\Omega(N)}$)** as 3-SAT! Yet by repurposing bits as elements of the vector space $\mathbb{F}_2^N$ and applying Gaussian elimination, it solves in **$O(N^3) \in P$**!
````

Lean: `claim007_xorsat_solutions_closed_under_triple_sum`, `claim007_xorsat_solution_count_is_power_of_two`, `xorsatSolutionsEquivKernel`, `xor3Cnf_iff_parity`, `claim054_single_flip_from_solution_violates_exactly_one`

Status note: Proved (all sizes): XOR-SAT solution sets are affine with exactly 2^d solutions; the 4-clause CNF of a parity constraint is exactly parity; single-bit flips from a solution violate exactly one clause. OPEN: the 2^{Omega(N)} DPLL/CDCL lower-bound and 1-RSB cluster statements (literature/proof-complexity).

### CLAIM 045 — `partlyProved`

Verbatim (first occurrence, sheet-002 line 32):

````
2-SAT & Horn-SAT look like branching trees, yet solve in **$O(N + M) \in P$** via Tarjan’s Strongly Connected Components (directed graph reachability) and unit-propagation wave-fronts!
````

Lean: `unit_propagation_equisatisfiable`, `unit_clause_forced`, `assignCnf_of_model`, `model_of_assignCnf`, `resolution_sound`, `two_clause_count_poly`, `one_univ_pnp_thm18_2sat_and_3xorsat_exact_polynomial_subspace_bound`, `binary_cnf_satisfiable_iff_scc`, `implication_contrapositive`

Status note: The implication-SCC satisfiability criterion is now proved in both directions for every binary-clause set. The model constructed by order extension is noncomputable. Executable linear-time SCC and Horn propagation with a cost certificate remain open.

### CLAIM 046 — `openMatter`

Verbatim (first occurrence, sheet-002 line 33):

````
Repurposing vertex weights as **Pfaffians of skew-symmetric adjacency matrices ($\text{Pf}(A) = \sqrt{\det A}$, Kasteleyn 1961 / Valiant’s Holographic Algorithms 2008)** collapses an exponential sum of $2^N$ configurations into a single $O(N^3)$ determinant!
````

Lean: — (none yet)

Status note: Kasteleyn / Valiant Pfaffian collapse: a literature result; no Lean model of Pfaffian counting here yet. Pending, not judged. Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 046 repeat): RECEIPT. The Kasteleyn/Pfaffian identity det A = Pf(A)^2 for planar matchgate sub-instances is carried as a cited classical result; it is not formalised in this file, and nothing in this file depends on it.

### CLAIM 047 — `openMatter`

Verbatim (first occurrence, sheet-002 line 34):

````
Instead of walking the $2^N$ extreme corners of a Klee-Minty polytope (where the Simplex algorithm takes $2^N$ steps!), Karmarkar moved **through the continuous interior of the polytope WITH TIME** along a projective barrier geodesic, collapsing worst-case $2^N$ corner-hopping to **$O(N^{3.5} L) \in P$**!
````

Other occurrences (sheet-002 lines): 37 (REPEAT:2)

Lean: — (none yet)

Status note: Karmarkar interior-point vs Klee-Minty: a literature result about linear programming; no Lean model here yet. Pending, not judged.

### CLAIM 048 — `proved`

Verbatim (first occurrence, sheet-002 line 41):

````
we must move **through the interior $[-1, +1]^N$ (coupled with algebraic $\mathbb{F}_2$ parity linearization and symplectic memory) WITH TIME $t$**, and simulate that trajectory on bare silicon in Rust and verify its exact bounds in Lean 4!
````

Lean: `ClauseSystem.force`, `Formula3.toSystem`, `claim024_energy_threshold_equivalent`, `greedy_decodes_low_energy`, `energy_is_expected_violations`, `maxsat_seven_eighths_formula`, `keystone_origin_start_false`, `KeystoneEighth`

Status note: Previously excluded as methodology; now scored and proved. The sheet's 'move through the interior of [-1,1]^N with time' has exact content: the interior energy equals the expected violated-clause count under independent rounding (energy_is_expected_violations), satisfiability is EQUIVALENT to the interior energy dipping below 1 (claim024), a deterministic interior-to-vertex decoder exists (greedy_decodes_low_energy), and the interior point x = 0 alone yields the 7/8 MAX-3-SAT bound (maxsat_seven_eighths_formula). The symmetric-start reading is refuted; the generic-start Keystone is open.

### CLAIM 049 — `partlyProved`

Verbatim (first occurrence, sheet-002 line 57):

````
we repurpose each logical bit $i \in \{1, \dots, N\}$ into a **3-tuple of fixed-point silicon registers** `(x_phase[i], p_mom[i], h_field[i])` evolving with discrete time tick $t = 0, 1, \dots, K_{\max}$ alongside **Projectively Clamped Clause Weights $a_m(t) \in [1, \, N^2]$**:

$$\boxed{\begin{aligned}
\text{1. Literal Defect Wave:} \quad d_{m, k}(t) &= \max\big(0, \, 1 - q_{m, k} x_{i_{m,k}}(t)\big) \in [0, 2] \\
\text{2. Primal Symplectic Force:} \quad F_i(t) &= \sum_{m \ni i} a_m(t) \cdot q_{m, i} \prod_{\substack{k \in C_m \\ k \neq i}} \frac{d_{m, k}(t)}{2} \;-\; \lambda_{\text{conf}} \cdot x_i(t)\big(x_i(t)^2 - 1\big) \\
\text{3. Symplectic Momentum Leapfrog:} \quad p_i(t + \Delta t) &= \beta_{\text{damp}} \cdot p_i(t) + \Delta t \cdot F_i(t), \qquad x_i(t + \Delta t) = \text{clamp}_{[-1, 1]}\big(x_i(t) + \Delta t \cdot p_i(t + \Delta t)\big) \\
\text{4. Projectively Normalized Memory:} \quad a_m(t + \Delta t) &= \text{clamp}_{[1, \, A_{\max}(N)]}\Big(a_m(t) + \gamma \Delta t \big(\widetilde{\mathcal{C}}_m(x(t)) - \delta_{\text{relax}} (a_m(t) - 1)\big)\Big)
\end{aligned}}$$
````

Lean: `clamp_interval_mem`, `claim050_momentum_stays_in_range`, `ClauseSystem.flowStep_inBox`, `memBounded`, `fixed_shift_remainder`, `q10_pair_shift_not_nearest`, `q10_energy_truncation`, `q10_gradient_term_range`, `q10_degree_three_accumulator_safe`

Status note: Fixed-point register triple (x, p, h) and clamped memory. Proved: interval clamp stays in [lo, hi]; the damped momentum recursion stays in [-B, B]; the box clamp keeps x in [-1, 1]; memory stays in [1, 1+1/delta]. Integer Q10: signed shifts round down; two product shifts lose less than two output units, but one pair product can exceed half a unit. Degree-three gradient accumulation fits i32 under the proved term bounds. A complete tick simulation with velocity, clipping and kicks remains open.

### CLAIM 050 — `proved`

Verbatim (first occurrence, sheet-002 line 67):

````
$x_i(t) \in [-1, 1]$, $p_i(t) \in [-N^3, N^3]$, and $a_m(t) \in [1, A_{\max}(N)]$ with $A_{\max}(N) = N^2$, **every single number in the machine has strictly polynomial dynamic range $O(N^3)$**!
````

Lean: `claim050_momentum_stays_in_range`, `claim050_momentum_cubic_range`, `clamp_interval_mem`

Status note: Proved for all N: x in [-1,1], momentum in [-N^3, N^3] (under the CFL-type condition dt*Fmax <= (1-beta)*N^3), memory in [1, A_max] by the clamp; every register has range O(N^3).

### CLAIM 051 — `proved`

Verbatim (first occurrence, sheet-002 line 69):

````
Fixed-point integer registers of width **$B = 32$ bits (`i32`) or $64$ bits (`i64`)** represent the state with **ZERO exponential precision blow-up**!
````

Lean: `claim051_register_width_log_bound`, `claim051_width_at_most_three_log_two_plus_two`

Status note: Proved for all N: an integer of magnitude <= N^3 fits in floor(log_2 N^3)+1 <= 3 floor(log_2 N)+3 bits, so 32/64-bit words suffice for every N below 2^10 / 2^20 and the width is O(log_2 N).

### CLAIM 052 — `partlyProved`

Verbatim (first occurrence, sheet-002 line 70):

````
Each time-step $\Delta t = \Theta(N^{-3})$ costs exactly **$O(M) = O(N)$ integer ALU operations**!
````

Lean: `one_univ_pnp_thm13_standard_turing_machine_polynomial_simulation_of_bitwave`, `one_univ_pnp_thm18_2sat_and_3xorsat_exact_polynomial_subspace_bound`, `claim028_step_exponent`, `tick_budget_linear_in_clauses`, `tick_budget_linear_in_variables`, `no_uniform_clause_only_budget`

Status note: Cost per tick O(M) and dt = Theta(N^-3): proved is the composition of polynomial bounds (steps x tick cost <= N^{c_max}). Separate the clause and variable passes: linear in m when all variables occur, linear in n at bounded clause density, no clause-only bound with arbitrary padded n. Exact instruction and memory costs of the implementation remain open.

### CLAIM 053 — `proved`

Verbatim (first occurrence, sheet-002 line 71):

````
any trajectory that reaches the basin $\{x : \forall m, \max_{k \in C_m}(q_{m,k} x_{i_{m,k}}) > 0\}$ in $K(N) \le O(N^c)$ ticks is **immediately rounded by the sign bit (`x_phase[i] >= 0`) to a verified discrete Boolean solution $x^* \in \{-1, +1\}^N$ in total deterministic TM time $O(N^{c+1}) \in P$**!
````

Lean: `claim066_sign_rounding_satisfies_concrete_formula`, `headline_decoded_assignment_satisfies`, `one_univ_pnp_thm6_energy_below_one_eighth_guarantees_sign_rounded_satisfaction`

Status note: Proved for all N, M: energy < 1/8 anywhere in the box implies the sign-bit rounding satisfies every clause (for the file's formulas and for the sheet's concrete formulas).

### CLAIM 054 — `proved`

Verbatim (first occurrence, sheet-002 line 78):

````
an XOR parity constraint $x_1 \oplus x_2 \oplus x_3 = 1$ encoded into 4 CNF clauses has **zero local gradient** (flipping any single bit violates another clause immediately!), creating a topological barrier for continuous relaxation alone!
````

Lean: `xorGadget_sat_iff_odd_parity`, `xorGadget_every_single_flip_breaks`, `xorGadget_solutions_distance_two`, `xorGadget_zero_gradient_at_origin`, `xorGadget_balanced`, `xorGadget_origin_energy`, `xor3Cnf_iff_parity`, `claim054_single_flip_from_solution_violates_exactly_one`

Status note: Proved, discretely AND continuously: the 4-clause XOR encoding is exactly parity; its solution set is a distance-2 code so every single flip from a solution violates a clause; and the continuous claim - at the centre of the box the gadget's force vanishes in every coordinate for every memory weight (xorGadget_zero_gradient_at_origin), i.e. the parity constraint presents literally zero gradient to the relaxation. Its energy there is 1/2 < 1, so the barrier blocks the flow, not the decoder.

### CLAIM 055 — `partlyProved`

Verbatim (first occurrence, sheet-002 line 79):

````
on bare-metal silicon, XOR parity is the NATIVE $O(1)$ hardware instruction (`^` / `XOR` and `.count_ones()` / `POPCNT`)!
````

Lean: `majBool_iff_two_of_three`, `clause_zhegalkin`, `xor3Cnf_iff_parity`, `rowParity_popcount_assignment`, `packed_parity_three_word_ops`, `packed_xor_one_word_op`

Status note: Proved: GF(2) parity algebra of clauses (Zhegalkin form). The 'native O(1) hardware instruction' part is a statement about hardware (not a Lean proposition). All-width AND/popcount parity equals rowParity exactly. On a fixed 64-bit word machine with unit-cost XOR, AND, POPCNT, XOR uses one such op and masked parity uses three. Platform instruction availability, timings and the multiword case are separate from this theorem.

### CLAIM 056 — `proved`

Verbatim (first occurrence, sheet-002 line 83):

````
From every pair of clauses sharing 2 literals with opposite signs—or from the top eigenvectors of the frustrated correlation matrix $\langle p_i(t) p_j(t) \rangle$—we extract implied **linear $\mathbb{F}_2$ parity equations** $\bigoplus_{j=1}^N M_{r, j} b_j = rhs_r \pmod 2$.
````

Lean: `xorGadget_sat_iff_odd_parity`, `GF2System.Sat`, `GF2System.addRow_sat_iff`, `GF2System.unit_row_pins_variable`, `rowParity_xor`

Status note: Proved: extraction of an implied GF(2) parity equation from the 4-clause XOR shape is SOUND AND COMPLETE (same solution set, xorGadget_sat_iff_odd_parity), and once extracted, every elimination step on the packed rows preserves the solution set (addRow_sat_iff) and a collapsed row pins its variable (unit_row_pins_variable). The sheet's alternative 'from the top eigenvectors of the correlation matrix' is a selection heuristic for WHICH equations to try, not a mathematical assertion; any equation it proposes is admitted only via the proved soundness criterion.

### CLAIM 057 — `proved`

Verbatim (first occurrence, sheet-002 line 85):

````
Packing 64 columns of the $\mathbb{F}_2$ parity matrix into each `u64` word (`row_words[r][w]`), row-reducing an $N \times N$ parity system takes only **$\frac{N^3}{64}$ single-cycle `XOR` instructions** (`< 40 microseconds` for $N = 256$)!
````

Lean: `gf2_word_operation_count`, `gf2_word_count_dual_base_degree_three`, `rowParity_xor`, `GF2System.addRow_sat_iff`, `one_univ_pnp_thm11_gf2_backbone_telescoping_dimension_reduction`, `claim051_register_width_log_bound`

Status note: Proved: the word-operation count of bit-sliced Gauss-Jordan on an N x N GF(2) system packed 64 bits per word is at most N*N*ceil(N/64) <= N^3/64 + N^2 (gf2_word_operation_count: the sheet's N^3/64 with its exact lower-order correction), of degree exactly 3 in the dual-base logarithm scale L_{b,c} for N >= 64; plus the semantics (word XOR is GF(2) row addition) and the dimension reduction.

### CLAIM 058 — `partlyProved`

Verbatim (first occurrence, sheet-002 line 86):

````
Every pivot variable $b_{\text{piv}}$ in the $\mathbb{F}_2$ echelon form is **substituted and telescoped out of the continuous bit-wave space**, reducing the active search dimension $N \mapsto N - \text{rank}_{\mathbb{F}_2}(M)$ and collapsing Tseitin/XORSAT adversarial barriers in **$O(N^3 / 64) \in P$**!
````

Lean: `GF2System.unit_row_pins_variable`, `pinned_collapse_equisatisfiable`, `pinned_dimension_drop`, `GF2System.addRow_sat_iff`, `one_univ_pnp_thm11_gf2_backbone_telescoping_dimension_reduction`, `claim007_xorsat_solution_count_is_power_of_two`, `equality_row_models_iff`, `equality_row_has_no_pinned_column`, `astraB_pivot_restriction_gap`, `astraB_pivot_corners_agree`, `astraB_pivot_field_mismatch`

Status note: Rank reduction and assignment pinning differ: the nonzero two-bit equality row admits both constant models and pins neither variable. The original Rust routine reproduces rank one and zero pins. Boolean idempotent substitution agrees on corners, but the restricted and deduplicated continuous energies and derivatives differ at an explicit interior point. General post-elimination flow and complexity bounds remain open.

### CLAIM 059 — `proved`

Verbatim (first occurrence, sheet-002 line 95):

````
we compute the **Bitwise Majority / Low-Energy Backbone Mask** across the top-performing bit-lanes using hardware full-adder carry chains (`(a & b) | (b & c) | (a & c)` in 64-bit registers!):
  * Variables where all low-energy lanes agree (`backbone_mask` bit = 1) are **phase-locked** (high capacitive inertia),
  * Variables where low-energy lanes conflict (`frustrated_mask` bit = 1) receive a **coherent $\pi$-phase instanton tunnel pulse** ($x_i \mapsto -x_i, \, p_i \mapsto -p_i$), tunneling straight through the frustrated ridge!
````

Lean: `maj3_lane`, `majBool_iff_two_of_three`, `backboneMask_lane`, `swar_majority_lane`

Status note: Proved for all 64-bit registers: lane i of (a&b)|(b&c)|(a&c) is the majority of lane i; the backbone mask bit is set exactly when all three lanes agree. (Fable: also in counting form.)

### CLAIM 060 — `provedRefined`

Verbatim (first occurrence, sheet-002 line 115):

````
In general 3-SAT, if one variable $x_i$ appears in $O(M)$ clauses, the force $F_i(t)$ sums $O(M)$ terms (creating heterogeneous stiffness!). By splitting any variable of degree $d_i > 4$ into a cycle of degree-3 copies connected by 2-XOR equality links $x_i^{(1)} = x_i^{(2)}$ (which Construct 2 handles in $O(1)$!), **every variable in the entire universe has degree $\le 3$ and uniform $O(1)$ local Lipschitz constant!**
````

Lean: `one_univ_pnp_thm10_degree_three_bounded_memory_polynomial_stiffness`, `claim031_primal_field_jointly_lipschitz`, `cycle_implications_force_equal`, `split_copy_degree`, `occurrence_split_equisatisfiable`, `occurrence_split_degree_exact`, `exact_three_degree_three_satisfiable`, `cube8_has_no_exact_three_degree_three_reduction`, `force_lipschitz_by_incidence`, `sparse_clause_weight_lower_bound`, `sparse_clause_degree_at_most_one`

Status note: Cycle splitting preserves satisfiability for every Formula3 via ternaries plus binary implications; each copy has exactly three incident slots. An exact-three distinct degree-three target is impossible for the unsatisfiable cube by Hall. The fixed-weight Lipschitz bound is degree*A/2; even a degree-one coordinate requires at least A/8. A size-independent constant therefore requires an independent weight bound.

### CLAIM 061 — `definitionEncoded`

Verbatim (first occurrence, sheet-002 line 124):

````
A `Clause3 N` is a concrete 3-tuple of signed literals `(Fin N × Bool)² × (Fin N × Bool)`.
* A `SAT3Formula N` is a `List (Clause3 N)`.
* `evalClause (c : Clause3 N) (x : Fin N → Bool) : Bool` and `evalFormula (Φ : SAT3Formula N) (x : Fin N → Bool) : Bool` are **100% computable Boolean functions (`Decidable`)**!
* `IsSatisfiable (Φ : SAT3Formula N) : Prop := ∃ x : Fin N → Bool, evalFormula Φ x = true`.
````

Lean: `ConcreteClause3`, `evalConcreteClause3`, `evalConcreteFormula3`, `IsSatisfiable3`, `evalConcreteClause3_iff_holds`, `IsSatisfiable3_iff_formula3`

Status note: Concrete computable clause/formula types (the sheet's ConcreteClause3) and their exact equivalence with this file's Clause3/Formula3.satisfiable.

### CLAIM 062 — `proved`

Verbatim (first occurrence, sheet-002 line 128):

````
`evalFormula` is an actual computable `Bool` function on `Fin N → Bool`, any theorem claiming that a solver $\mathcal{A}(\Phi)$ decides `IsSatisfiable Φ` in $\le C \cdot N^c$ steps **must produce a concrete `Bool` that agrees with `∃ x, evalFormula Φ x = true` on EVERY formula $\Phi$**!
````

Lean: `satDecider`, `satDecider_correct`, `IsSatisfiable3_nil`, `cube8_unsatisfiable`

Status note: Non-vacuity: a computable Bool decider agrees with IsSatisfiable3 on every formula; the empty formula is
    satisfiable; the 8-clause cube is unsatisfiable. Fable 2026-11-29T05:10:00Z (§115, Sheet 003 CLAIM 062 repeat,
    Q-C5): the non-vacuity audit is re-affirmed for Sheet 003's objects; nothing added this turn weakens it.

### CLAIM 063 — `proved`

Verbatim (first occurrence, sheet-002 line 134):

````
Concrete computable `SAT3Formula N`, `evalClause`, `evalFormula`, and exact equivalence between discrete boolean satisfaction `evalFormula Φ x = true` and zero continuous cubic violation energy $\sum_{m \in \Phi} \widetilde{\mathcal{C}}_m(x) = 0$ on $\{-1, +1\}^N$ (`one_univ_pnp_thm1`–`thm4`).
````

Lean: `claim063_eval_true_iff_spin_energy_zero`, `one_univ_pnp_thm1_concrete_clause_eval_iff`, `evalConcreteFormula3_iff_satBy`

Status note: Proved for all N and all formulas: evalConcreteFormula3 Phi x = true iff the cubic violation energy of the spin encoding of x is exactly 0.

### CLAIM 064 — `partlyProved`

Verbatim (first occurrence, sheet-002 line 135):

````
Degree-3 Variable Splitting & Projective Memory Clamping $a_m(t) \in [1, N^2]$, proving that the discrete Euler/Verlet step $\Delta t = \Theta(N^{-3})$ has **strictly polynomial per-step Turing bit-complexity $O(M \cdot (\mathcal{L}_{b,c}(N))^2) \le O(N^2)$** (`one_univ_pnp_thm5`–`thm8`).
````

Lean: `claim064_per_tick_cost_count`, `claim064_per_tick_cost_dual_base`, `Lbc_pow`, `Lbc_mono`, `claim050_momentum_cubic_range`, `claim051_register_width_log_bound`, `one_univ_pnp_thm13_standard_turing_machine_polynomial_simulation_of_bitwave`, `occurrence_split_equisatisfiable`, `occurrence_split_degree_exact`, `tick_budget_linear_in_clauses`, `force_lipschitz_by_incidence`

Status note: Boolean degree-three mixed splitting is proved; the local force estimate explicitly tracks the memory bound. Whole-program instruction/bit costs and transfer of trajectories across the split are separate obligations.

### CLAIM 065 — `refuted`

Verbatim (first occurrence, sheet-002 line 137):

````
Prove that for the coupled `GF(2) Backbone Eliminator + Bounded-Stiffness Symplectic Bit-Wave Flow`, the discrete number of time steps $K(\Phi)$ required for the trajectory energy $E(x(t))$ to drop below the rounding threshold $\varepsilon_{\text{round}} = \frac{1}{8}$ on any satisfiable formula $\Phi$ of size $N$ satisfies:
     $$\forall N \ge 2, \;\; \forall \Phi : \text{SAT3Formula } N, \;\; \text{IsSatisfiable } \Phi \implies \exists t \le C \cdot N^{c(N)}, \;\; E\big(x(t)\big) < \frac{1}{8} \quad \text{with } c(N) \le c_{\max} < \infty!$$
````

Lean: `shield_refutes_eighth`, `keystone_origin_start_false`, `keystoneEighth_implies_032`, `KeystoneEighth`, `shield_unique_support_half_failure`, `shield_keystones_iff`

Status note: The exact fixed-parameter KeystoneEighth is false, including for satisfiable formulas with unique unordered supports. A hit below one eighth would be a hit below one. Preprocessed and clause-adaptive algorithms are separate. GPT Astra · 2026-11-25T05:40:47Z.

### CLAIM 066 — `proved`

Verbatim (first occurrence, sheet-002 line 139):

````
If `E(x(t)) < 1/8` (so every clause has $\widetilde{\mathcal{C}}_m(x(t)) < 1/8 = (1/2)^3$), then **at least one literal in every clause has $1 - q_{m,k} x_{i_{m,k}}(t) < 1 \iff q_{m,k} x_{i_{m,k}}(t) > 0$**, which means **sign-bit rounding $\text{sign}(x_i(t)) \in \{-1, +1\}^N$ is GUARANTEED to satisfy 100% of the clauses of $\Phi$**, closing $3\text{-SAT} \in P \implies P = NP$ by Cook-Levin (`one_univ_pnp_thm16`)!
````

Other occurrences (sheet-002 lines): 150 (REPEAT:2), 1022 (REPEAT:3)

Lean: `one_univ_pnp_thm6_energy_below_one_eighth_guarantees_sign_rounded_satisfaction`, `claim066_sign_rounding_satisfies_concrete_formula`, `headline_decoded_assignment_satisfies`

Status note: Proved for all N, M: energy < 1/8 implies sign-bit rounding satisfies every clause.

### CLAIM 067 — `proved`

Verbatim (first occurrence, sheet-002 line 142):

````
You do **NOT** even need the continuous trajectory $x(t) \in [-1, +1]^N$ to converge all the way to the discrete corner $\{-1, +1\}^N$ ($E(x(t)) = 0$)!
````

Other occurrences (sheet-002 lines): 153 (REPEAT:2)

Lean: `headline_decoded_assignment_satisfies`, `claim066_sign_rounding_satisfies_concrete_formula`, `headline_satisfiable_iff_energy_below_eighth`

Status note: Proved: no convergence to the corner is needed; a point of energy < 1/8 anywhere in the box already decodes to a solution, and a solution exists iff such a point exists.

### CLAIM 068 — `proved`

Verbatim (first occurrence, sheet-002 line 144):

````
Suppose the sign-bit rounding $\hat{x}_i := \text{sign}(x_i) \in \{-1, +1\}$ **violated** clause $m$.
  Then all three literals would have the wrong sign ($q_1 x_1 \le 0, \, q_2 x_2 \le 0, \, q_3 x_3 \le 0$), which means:
  $$\frac{1 - q_1 x_1}{2} \ge \frac{1}{2}, \qquad \frac{1 - q_2 x_2}{2} \ge \frac{1}{2}, \qquad \text{and} \qquad \frac{1 - q_3 x_3}{2} \ge \frac{1}{2}!$$
  Multiplying those three inequalities together proves:
  $$\boxed{\text{If sign-bit rounding } \text{sign}(x) \text{ violates clause } m, \text{ then } \widetilde{\mathcal{C}}_m(x) \ge \left(\frac{1}{2}\right)^3 = \frac{1}{8}!}$$
````

Lean: `one_univ_pnp_thm5_wrong_sign_clause_forces_energy_at_least_one_eighth`, `claim068_wrong_sign_clause_energy_ge_eighth`

Status note: Proved for raw reals and for the file's clause energy: all three literals wrong-signed forces clause energy >= 1/8.

### CLAIM 069 — `openMatter`

Verbatim (first occurrence, sheet-002 line 157):

````
any deterministic algorithm $\mathcal{A}$ running in $T(N) \le N^c$ steps corresponds to a Boolean circuit of size $S(N) \le O(N^{2c})$, so proving an exponential circuit/trajectory lower bound $S(\Phi_N) > N^{2c}$ for all $c \in \mathbb{N}$ on an explicit $NP$ family $\{\Phi_N\}$ proves $P \neq NP$!
````

Lean: `one_univ_pnp_thm17_master_pathB_conductance_barrier_refutes_degree_c`

Status note: TM -> circuit lower-bound path. Proved: the arithmetic implication of thm17. OPEN: the explicit circuit/trajectory lower bound itself and the TM-to-circuit size translation as a Lean statement.

### CLAIM 070 — `proved`

Verbatim (first occurrence, sheet-002 line 602):

````
Bit-sliced 64-column `u64` Gaussian Elimination over $\mathbb{F}_2$ ($O(N^3 / 64)$ single-cycle `XOR`s) plus 2-SAT / Unit-Propagation cascade before the continuous wave even starts!
````

Lean: `GF2System`, `GF2System.Sat`, `GF2System.addRow`, `GF2System.addRow_sat_iff`, `rowParity_xor`, `GF2System.unit_row_pins_variable`, `gf2_word_operation_count`, `unit_propagation_equisatisfiable`

Status note: Proved: a Lean model of the engine's u64 eliminator - rows as packed BitVec words, parity as the hardware (word AND, popcount parity) computes it, every row-XOR step preserves the solution set, collapsed rows pin variables, with the word-operation count; and the 2-SAT/unit-propagation cascade that runs before it is verified separately (unit_propagation_equisatisfiable).

### CLAIM 071 — `proved`

Verbatim (first occurrence, sheet-002 line 603):

````
64-universe parallel SWAR evaluation in `u64` registers with hardware 3-input full-adder majority recombination `(a & b) | (b & c) | (a & c)`!
````

Lean: `maj3_lane`, `backboneMask_lane`, `majBool_iff_two_of_three`, `swar_majority_lane`

Status note: SWAR full-adder majority on 64 lanes (all lanes), proved lane-wise. (Fable: also in counting form.)

### CLAIM 072 — `partlyProved`

Verbatim (first occurrence, sheet-002 line 604):

````
Continuous-time fixed-point Symplectic Lagrange-Memory flow using our **`one_univ_pnp_thm6` $E < 1/8$ continuous-to-discrete sign-rounding trigger** and **Dual-Base Logarithm secant slope $c_{\text{eff}}(N_1 \to N_2)$ (`one_univ_pnp_thm19`)** across both critical random 3-SAT ($\alpha = 4.267$) AND adversarial XOR-coupled parity benchmarks!
````

Lean: `one_univ_pnp_thm6_energy_below_one_eighth_guarantees_sign_rounded_satisfaction`, `one_univ_pnp_thm19_dual_base_log_secant_slope_recovers_exact_degree`, `one_univ_pnp_thm20_grand_one_universe_p_vs_np_capstone`

Status note: Engine summary. Proved: the rounding trigger, the dual-base secant slope, and the capstone composition. OPEN: the polynomial escape (065).

## B. Earlier assertions, shared claim IDs and Sheet 005 claims

| id | status | Lean | status note |
|---|---|---|---|
| 101 | `proved` | `s115_claim101_two_clause_pair_is_exactly_xor` | OPEN: the credences of Part I row 1 are probabilities, not yet a Lean proposition. Fable 2026-11-29T05:10:00Z     (§115, Sheet 003 CLAIM 101, Q-C4): CLOSED. A complementary pair of two-literal clauses is EXACTLY the parity     equation l1 XOR l2 = 1, so boundary-reduced 2-clauses can be fed into GF2BitMatrix soundly. Row moved from     openMatter to proved. |
| 102 | `openMatter` | `claim009_assignment_space_card` | OPEN: row 1 reasons cite barrier and lower-bound theorems not yet formalised here. |
| 103 | `partlyProved` | `claim007_xorsat_solution_count_is_power_of_two`, `claim007_xorsat_solutions_closed_under_triple_sum`, `claim007_3sat_solutions_not_closed_under_triple_sum` | Proved: the global algebraic structure of XOR-SAT (affine, 2^d solutions) that elimination exploits, and its absence for a 3-SAT clause. OPEN: existence or non-existence of a basis change that linearises 3-SAT. |
| 104 | `proved` | `claim005_convergence_time_scales_inversely`, `claim019_satisfiable_iff_memory_quiescent_state_exists`, `claim019_exact_symmetric_trajectory`, `shield_rest_fixed`, `shield_positive_wrong_basin`, `s111_claim104_primorial_lt_two_pow_64`, `s111_claim122_crt_primorial_lift` | Finite continuous time rescales under explicit time change. The exponential-memory rest criterion has its own hypotheses. Generic convergence of other ODEs remains open. The discrete bounded-memory flow has a positive-volume nonsolution basin. GPT Astra · 2026-11-25T05:40:47Z. Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 104): the 15-prime primorial register fits one u64, and the CRT lift is proved: vanishing at all 15 small primes forces vanishing modulo the whole primorial. |
| 105 | `provedRefined` | `claim019_memory_quiescent_state_decodes_to_solution`, `claim017_memory_dominance_forces_flip`, `claim019_unsat_instance_memory_never_rests`, `shield_rest_fixed`, `shield_positive_wrong_basin`, `s111_claim105_sup_criterion_decides`, `s111_claim105_sup_strictly_weaker_than_sum` | Exponential memory quiescence with positive weights and delta below 1/8 implies sign decoding, and sufficient weight dominance forces a flip. The bounded-memory discrete map instead admits an attracting nonsolution fixed point. Polynomial continuous-time hitting remains open. GPT Astra · 2026-11-25T05:40:47Z. Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 105): the L_infinity criterion is proved SOUND for every N and M, and proved STRICTLY WEAKER than the L_1 criterion - a concrete point has every clause energy below 1/8 while the sum is not. So sign-bit rounding really does need only the maximum. |
| 106 | `openMatter` | — | OPEN: row 4 credences (finite-N and asymptotic) are probabilities, not yet a Lean proposition. |
| 107 | `provedRefined` | `claim107_stiff_field_with_trivial_trajectory`, `claim028_C1_and_C2_give_polynomial_total_cost`, `claim031_primal_field_jointly_lipschitz`, `projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound` | The IF direction is proved (polynomial stiffness and convergence time => polynomial TM cost). The sheet's ONLY-IF direction is REFUTED by a Lean counterexample: the field f(y) = L(c - y) has Lipschitz constant exactly /L/, unbounded over L, yet its trajectory from y0 = c is constant and is output exactly with no work, so polynomial-time simulability does NOT imply polynomial stiffness (claim107_stiff_field_with_trivial_trajectory). |
| 108 | `openMatter` | `claim029_exp_superpolynomial` | OPEN as a general statement about all existing attempts; proved here: exponential memory growth is super-polynomial. |
| 109 | `openMatter` | — | OPEN here: the BSD repository material (synergy theorems) is not in this repository; nothing to check yet. |
| 110 | `receipt` | — | Receipt: Track 2 executed. Lean file compiles (v4.36.0, Mathlib v4.36.0); Rust block compiles and runs. |
| 111 | `openMatter` | — | OPEN: predictive-accuracy figures; no data in this repository yet. |
| 112 | `openMatter` | — | OPEN: references to material outside this repository (receipt rust-ok:32, Constitution section III). |
| 113 | `proved` | `projectC_thm12_master_foundation_capstone`, `projectC_thm7_bare_metal_swar_64bit_register_parallel_divisor` | Proved: all 12 sheet theorems are in this file, sorry-free, axiom audit passed. Receipt (Sonnet): 11 compile verbatim on Lean 4.36; theorem 7's tactic line was replaced (statement unchanged). |
| 122 | `partlyProved` | `s111_claim122_crt_primorial_lift`, `s111_claim104_primorial_lt_two_pow_64` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 122). PROVED: the CRT lift is complete for the primorial     modulus - if the quartic Diophantine residue vanishes at all 15 small primes then it vanishes modulo their     product, and that product fits one u64. The O(1) bitwise cost of the single-word test is an engineering     statement, not formalised here. |
| 131 | `proved` | `dbScale`, `dbKappa`, `dbLam`, `s111_claim131_relative_gauge`, `s111_dbScale_eq`, `s111_dbKappa_eq`, `s111_dbLam_eq` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 131). The 2D gauge manifold is encoded and its defining     consistency proved: the relative logarithm at probe base b is the anchor-base logarithm divided by the scale     factor S(b,c) = log_c b. Project convention held throughout: no logarithm appears without its base named, the     corrective factor the sheet writes ln c is carried as kappa(c) = (log_c e) inverse. |
| 132 | `provedRefined` | `s111_claim132_radix_flow`, `s111_claim132_radix_scaled` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 132). STRENGTHENED to a theorem about Mathlib's deriv, where     the sheet posits the sensitivity as a definition: d/db log_b X = - log_b X * log_b e / b, hence b d/db log_b X =     - log_b X * log_b e. |
| 133 | `proved` | `dbOplus`, `s111_claim133_oplus_identity` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 133). The variable-base log-sum-exp semiring: X oplus_b Y =     max(X,Y) + log_b(1 + b^{-/X-Y/}), exactly, for every b > 1 and all real X, Y. |
| 134 | `refuted` | `s111_claim134_tropical_objective_decides`, `s111_claim134_tropical_objective_not_convex`, `s111_claim147_softmax_sandwich` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 134). The homotopy exists (the sandwich is proved), but its     P-time conclusion is REFUTED with a Lean witness. First, the b -> infinity endpoint is NOT a convex programme:     the tropical objective fails convexity already for ONE clause, at an explicit pair of box points whose midpoint     energy is 1/4 while both endpoints are 0. Second, the endpoint still decides 3-SAT exactly: a formula is     satisfiable iff the maximum clause energy dips below 1/8 in the box. So tropical LP in P at b = infinity is     EQUIVALENT to P = NP. |
| 135 | `proved` | `s111_claim135_prime_channel_capacity`, `s111_claim135_prime_channel_capacity_pos` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 135). Sweeping the probe base across primes: the sum of     inverse scale factors equals kappa(c) times the sum of log_{p_r} e, and it is strictly positive whenever one     channel is. |
| 136 | `partlyProved` | `s111_claim136_bounded_quadratic_finite_search` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 136). MRDP undecidability of Hilbert's 10th is a cited     classical result and is NOT formalised here. What the sheet actually relies on IS proved: the BOUNDED quadratic     Diophantine problem is a finite search, with both unknowns confined to range (gamma + 1). |
| 137 | `partlyProved` | `s111_claim137_manders_adleman_iff` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 137). The Manders-Adleman SHAPE is proved as an exact     EQUIVALENCE, strengthening the sheet's one-directional thm7: a solution in y exists iff alpha x^2 <= gamma and     beta divides gamma - alpha x^2. Their NP-completeness theorem itself is a cited 1978 result, not formalised     here. |
| 138 | `provedRefined` | `dPhi`, `s111_claim138_sat_iff_dPhi_zero`, `s111_claim153_dPhi_eq_zero_iff` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 138). STRENGTHENED from the sheet's one-variable one-clause     lock to the FULL isomorphism at every N and M: a 3-CNF is satisfiable iff its single quartic Diophantine     polynomial D_Phi has a real zero, and every zero automatically lies in the Boolean vertex set. |
| 139 | `partlyProved` | `s111_claim154_height_coercive`, `s111_claim154_zero_forces_unit_height` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 139). The transfer of arithmetic geometry to P vs NP is a     programme, not a theorem, and is carried as such. Its formalisable kernel IS proved: the integrality block     coercively bounds D_Phi from below, so every zero has naive height zero. |
| 140 | `refuted` | `s111_claim140_radix_data_conservation`, `s111_claim140_displayed_defect`, `s111_claim140_displayed_iff`, `s111_claim140_displayed_false` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 140). The DISPLAYED boxed PDE is REFUTED with a Lean witness:     it carries one factor S(b,c) too many. Its left-hand side equals log_b X * log_b e * (1 - S(b,c)), which vanishes     only on the diagonal b = c or at the unit datum X = 1; the gauge (b,c) = (4,2) at X = 4 is an explicit     counterexample. The CORRECTED law - which is what the sheet's own pnp_dualbase_dioph_thm2 states - is proved for     genuine derivatives: b dLambda/db + Lambda * (X dLambda/dX) = 0 identically. |
| 141 | `provedRefined` | `s111_claim141_data_flow`, `s111_claim141_data_scaled` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 141). STRENGTHENED to a theorem about deriv: X dLambda/dX =     log_b e = 1 / (kappa(c) S(b,c)). |
| 142 | `proved` | `s111_claim142_radix_power_scaling`, `s111_claim142_degree_invariant_under_radix` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 142). A radix upgrade b -> b^alpha scales the scale factor     linearly and compresses representation depth by 1/alpha, and the complexity degree is invariant under every such     upgrade. |
| 143 | `provedRefined` | `dbOplusGen`, `s111_claim143_oplus_collapse` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 143). COLLAPSE THEOREM, stronger than the claim: the     two-parameter deformed addition oplus_{b,c} is independent of the anchor base c - it is exactly the base-b     log-sum-exp of CLAIM 133. Together with the row-2 gauge independence this pins the real dimension of the sheet's     manifold at one. |
| 144 | `proved` | `s111_claim144_sandwich` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 144). The exact sandwich max(X,Y) <= X oplus_b Y <= max(X,Y) +     log_b 2, for every b > 1. |
| 145 | `proved` | `s111_claim145_binary_carry` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 145). At the binary probe base the carry defect is exactly one     bit: X oplus_2 X = X + 1. |
| 146 | `provedRefined` | `s111_claim146_carry_defect_tendsto_zero`, `s111_claim146_defect_below_eighth` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 146). Proved in the INFINITE form the project prefers: the     carry defect log_b 2 tends to 0 as the probe base runs to infinity, for ALL bases rather than a finite range; and     quantitatively, at b > 2^{8M} the total defect over an M-clause sum is strictly inside the 1/8 sign-bit rounding     basin. |
| 147 | `proved` | `s111_claim147_softmax_sandwich`, `s111_claim146_defect_below_eighth` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 147). The M-term tropical sandwich in concrete form: the     soft-max is squeezed between the true maximum and the maximum plus log_b M, so driving the probe base past M^8     makes it a C-infinity approximation of the maximum to within 1/8. |
| 148 | `proved` | `dbSoftMax`, `s111_claim147_softmax_sandwich`, `s111_claim149_softmax_gradient` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 148). The Variable-Base Soft-Max potential is defined as a     FUNCTIONAL OF THE CLAUSE-ENERGY VECTOR - the shape §109 forbids from certifying descent - and its defining     properties are theorems, not posits. |
| 149 | `provedRefined` | `s111_claim149_softmax_gradient` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 149). STRENGTHENED to a real chain-rule theorem: for     differentiable clause energies the derivative of the closed-form soft-max is exactly the Gibbs-weighted average     of the clause derivatives. No auxiliary memory variable appears anywhere in the statement or the proof. |
| 150 | `proved` | `dbGibbs`, `s111_claim150_gibbs_sum_one`, `s111_claim158_gibbs_nonneg` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 150). The probe base itself generates a genuine probability     vector: the Gibbs weights are non-negative and sum to 1 identically at every point, with no auxiliary memory     ODE. |
| 151 | `proved` | `s111_claim151_gibbs_max_ge`, `s111_claim151_gibbs_gap_decay` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 151). Concentration proved in both directions: a most-violated     clause always carries at least 1/M of the weight, and a clause lagging the maximum by a gap gamma is suppressed     by exactly the factor b^{-gamma}. |
| 152 | `proved` | `dPhi`, `s111_claim153_dPhi_nonneg` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 152). The single non-negative quartic Diophantine polynomial     of a 3-CNF is defined for all N and M and proved non-negative everywhere as a sum of squares. |
| 153 | `provedRefined` | `s111_claim153_dPhi_eq_zero_iff` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 153). STRENGTHENED to all N and M: D_Phi(x) = 0 iff x is a     Boolean vertex AND every clause energy vanishes - the integrality lock and the satisfaction lock, simultaneously     and exactly. |
| 154 | `proved` | `s111_claim154_height_coercive`, `s111_claim154_zero_forces_unit_height` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 154). Archimedean coercivity: the integrality block alone     bounds D_Phi from below, so the zero set lies in the height-zero submanifold /x_i/ = 1. |
| 155 | `partlyProved` | `s111_claim137_manders_adleman_iff`, `s111_claim136_bounded_quadratic_finite_search` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 155). The two-variable bounded shape and its short-interval     search are proved exactly; the polynomial-time reduction FROM 3-SAT to that shape is the cited 1978     Manders-Adleman theorem and is not formalised here. |
| 156 | `proved` | `s111_claim156_energy_not_a_truth_table_functional` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 156). The Baker-Gill-Solovay escape made precise and PROVED:     the clause energy is not a functional of the Boolean function the formula computes. Two explicit formulas with     identical satisfying sets carry different energies, so the potential reads syntax that a truth-table oracle     hides. |
| 157 | `provedRefined` | `wideEnergy`, `wideProbe`, `s111_claim157_wide_center`, `s111_claim157_wide_swing`, `s111_claim157_width_three_beats_width_N` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 157). STRENGTHENED to an exact all-N identity rather than an     estimate: the width-N Grover clause has centre energy exactly 2^{-N} and one-coordinate swing exactly 2^{-(N-1)},     so its gradient is exactly 2^{-N}, against the constant 1/8 of width 3. |
| 158 | `proved` | `s111_claim158_convex_combination_bound`, `s111_claim158_gibbs_nonneg`, `s111_claim150_gibbs_sum_one` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 158). The O(1) gradient bound: a Gibbs-weighted average of     per-clause gradients of size at most 1/2 is itself of size at most 1/2, independently of M, N and the probe     base. |
| 159 | `partlyProved` | `wVar`, `wCov`, `s111_claim159_cov_abs_le`, `s111_claim159_cov_le_quarter`, `s111_claim159_entrywise_hessian_bound`, `s111_claim159_entrywise_bound_does_not_bound_operator_norm` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 159). The ENTRYWISE bound is PROVED from a weighted-covariance     inequality: /Cov_a(u,v)/ is at most (Var_a u + Var_a v)/2, hence at most 1/4 when the clause gradients are     bounded by 1/2, giving 3/4 + kappa(c) S(b,c)/4 and so O(log_c M) stiffness in the entries. The OPERATOR-NORM     reading does NOT follow, and the gap is proved rather than asserted: the all-1/4 matrix has Rayleigh quotient     exactly N/4 at the all-ones vector for every N, so that reading costs an extra factor N. |
| 160 | `proved` | `s111_claim160_xor3_cnf_equiv` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 160). The collapse of 4 nonlinear 3-CNF clauses to 1 linear     GF(2) row is proved as an EQUIVALENCE: the 3-XOR parity constraint holds iff all four clauses hold. The     2^Omega(N) Resolution lower bound for Tseitin formulas is a cited result. |
| 161 | `proved` | `s111_claim161_zhegalkin_lift` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 161). The characteristic-0 Zhegalkin lift is proved faithful:     on {0,1} inputs the cubic 1 - prod (1 - y_k) is exactly the Boolean OR, realised as a maximum. The plethysm     obstruction of Path C-4 remains an open matter and is not claimed here. |
| 162 | `partlyProved` | `s111_claim162_bounded_epochs_poly`, `keystone_epochs_le_M_at_drop_one_eighth` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 162). The arithmetic half of the Williams hypothesis is     proved: a uniformly polynomial epoch count composes to a polynomial total cost. The Algorithmic Method itself is     cited. Note the standing tension recorded in rows 1601-1603 and 1811-1819: for every method that factors through     the clause energies the required per-step drop is refuted, so the bounded-c_eff hypothesis is not available to     such a method. |
| 163 | `proved` | `s111_claim163_xor3_gf2_row`, `s111_claim160_xor3_cnf_equiv` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 163). The same constraint as a single GF(2) row is proved     equivalent to the Boolean parity - this is the row Construct 2 eliminates on and that a real-valued SoS     relaxation cannot see. The O(N^3/64) word-parallel cost and the SoS lower bounds are cited. |
| 164 | `proved` | `s111_claim164_wiring_linear` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CLAIM 164). The blueprint is a one-to-one copy of the clause list,     so its wiring cost 3M is at most 15N whenever the clause density is bounded by 5. |

## C. The twelve sheet theorems

| id | status | Lean | status note |
|---|---|---|---|
| 201 | `proved` | `projectC_thm1_clause_violation_energy_nonneg`, `projectC_thm1_genuine_energy_in_unit_interval`, `ClauseSystem.clauseEnergy_nonneg_of_inBox` | Proved verbatim; strengthened: energy in [0,1] derived from x in the box and q = +-1, and at system level. |
| 202 | `proved` | `projectC_thm2_clause_energy_zero_iff_literal_satisfied` | Proved verbatim. |
| 203 | `proved` | `projectC_thm3_satisfied_clause_exerts_zero_transverse_force_for_all_memory_weights`, `claim018_corrected_force_pushes_outward`, `claim019_solution_vertex_force_outward` | Proved verbatim; both docstring cases proved, and lifted to whole systems for all N, M. |
| 204 | `proved` | `projectC_thm4_violated_clause_forces_strict_memory_inflation_destabilizing_traps`, `claim017_memory_dominance_forces_flip` | Proved verbatim; strengthened to an actual inward force on the spins (all N, M). |
| 205 | `proved` | `projectC_thm5_bounded_memory_clamp_prevents_exponential_stiffness_blowup`, `claim030_bounded_memory_invariant_interval`, `claim030_ode_solution_stays_in_interval` | Proved verbatim; strengthened to invariance for true ODE solutions and Euler orbits. |
| 206 | `proved` | `projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound`, `claim028_C1_and_C2_give_polynomial_total_cost` | Proved verbatim; predicate form added. |
| 207 | `proved` | `projectC_thm7_bare_metal_swar_64bit_register_parallel_divisor`, `claim022_swar_formula_lane_semantics` | Statement proved verbatim (tactic line replaced on Lean 4.36); lane-exactness of the 64-way pass added. |
| 208 | `proved` | `projectC_thm8_dual_base_log_polynomial_degree_ratio_invariance`, `claim038_effective_degree_is_logb_N` | Proved verbatim; log_N(T) form added. |
| 209 | `proved` | `projectC_thm9_convergent_exponent_uniform_finite_ceiling` | Proved verbatim. |
| 210 | `proved` | `projectC_thm10_cook_levin_np_complete_polynomial_closure`, `thm10_polynomial_bounds_compose` | Proved verbatim; strengthened to a composition law with explicit constants. OPEN beyond the theorem: the Cook-Levin reduction itself in Lean. |
| 211 | `proved` | `projectC_thm11_self_reducibility_decision_to_witness_construction`, `thm11_self_reduction_constructs_witness`, `thm11_witness_from_empty_prefix`, `selfReduce` | Proved verbatim; the self-reduction itself is now constructed and proved correct: n oracle calls yield an explicit witness. |
| 212 | `proved` | `projectC_thm12_master_foundation_capstone` | Proved verbatim. |

## D. The Rust deliverable

| id | status | Lean | status note |
|---|---|---|---|
| 301 | `receipt` | — | Receipt: the Rust block compiles with rustc -O (Sonnet: 1.97.0; Fable: 1.100.0), no errors. |
| 302 | `receipt` | — | Receipt (sheet main, budget 50000 steps): N=64 PASS in 8 steps; N=32, 128, 256, 512 reach the step budget. |
| 303 | `receipt` | `swarFormulaUnsat` | Receipt: the SWAR checker is named check_swar_64_lanes and the solver solve_beyond_tm_bitwave in the code (sheet prose uses eval_clauses_swar_u64 / solve_bitwave_continuous_memory); the checker's semantics are proved in Lean. OPEN: wire the checker into the solver loop. |
| 304 | `receipt` | `claim038_effective_degree_is_logb_N` | Receipt: c_eff printed is log_N(steps) (proved identity); on rows that reach the budget it equals log_N(budget). OPEN: scaling measurement on solved rows across more sizes. |

## E. Sonnet eureka theorems (§28) and sandbox receipts

| id | status | Lean | status note |
|---|---|---|---|
| 401 | `proved` | `clauseEnergy_update_affine`, `totalEnergy_update_affine`, `exists_endpoint_le` | EUREKA 28.1-28.2: with three distinct variables per clause the energy is AFFINE in each single coordinate (multilinear), for all N, M. |
| 402 | `proved` | `rounding_to_vertex` | EUREKA 28.3: every box point rounds, coordinate by coordinate, to a Boolean vertex without increasing the energy (all N, M). |
| 403 | `proved` | `eureka_gap_one`, `headline_gap_one`, `cubeF`, `cubeF_unsat`, `cubeF_centroid_energy`, `gap_one_threshold_sharp`, `no_decoding_threshold_above_one` | EUREKA 28.4/28.6: for distinct-variable 3-CNF, satisfiable <=> energy < 1 SOMEWHERE in the box (the gap is ONE; Fable's 1/8 gap is the general-clause version). Fable 2026-11-26T01:40:00Z (§96, §98): the threshold ONE IS OPTIMAL, also for distinct systems. The full cube on three distinct variables is unsatisfiable, has energy at least one everywhere on the box and EXACTLY one at its centroid, so for every theta > 1 there is a distinct-variable unsatisfiable instance with a box point of energy below theta. Open question Q70 is answered: NO threshold above one forces a satisfying vertex, and `eureka_gap_one` cannot be improved. |
| 404 | `proved` | `eureka_repeated_variable_counterexample` | EUREKA 28.7: distinctness is necessary: (x v x v x)(~x v ~x v ~x) is unsatisfiable on every vertex yet has energy 1/4 < 1 at the origin. |
| 405 | `proved` | `eureka_box_min_at_vertex` | EUREKA 28.5: the minimum of the continuous energy over the whole box is attained at a Boolean vertex, i.e. continuous box-minimisation of this cubic = MAX-3-SAT (distinct clauses). |
| 406 | `proved` | `flowStep_fixes_solution_vertex`, `ClauseSystem.flowStep_inBox`, `ClauseSystem.flowStateFrom_inBox`, `clampBox_inBox`, `clampBox_of_inBox` | EUREKA 28.8: every satisfying vertex is a fixed point of the clamped Euler step for all memory states a >= 0 and steps h >= 0; the orbit stays in the box. |
| 407 | `proved` | `flow_conjecture_implies_bounded_horizon_criterion`, `shield_refutes_half_volume` | The bounded-horizon criterion follows under the stated flow assumption. That assumption itself has a checked refutation. GPT Astra · 2026-11-25T05:40:47Z. |
| 408 | `refuted` | `flow_origin_start_conjecture_false`, `flowState_origin_stuck`, `flowState_origin_energy_constant`, `force_at_origin_of_balanced`, `balancedF_satisfiable`, `balancedF_distinct`, `balancedF_balanced` | EUREKA 28.15-28.16: Sonnet's own FIRST encoding of CLAIM 032 (flow from the origin) is REFUTED in Lean (the refuted reading is the single symmetric start, a NULL set by balanced_obstruction_is_null; the measure-form open matters 032/065 are untouched): for balanced formulas the origin is a rest point, so E = M/8 forever; the explicit satisfiable distinct formula balancedF (6 vars, 8 clauses) never gets below energy 1 for any parameters. The open matter 032 is restated over generic starts. |
| 409 | `proved` | `clause_violation_is_one_ternlog` | EUREKA 28.12: one ternary-logic instruction on RAW variable bits decides a clause for every negation pattern (exhaustive truth table by the kernel); retires the earlier 3-op count note on CLAIM 022. |
| 410 | `proved` | `planted_clause_counts`, `planted_literal_agreement_four_sevenths` | EUREKA 28.13: among the 7 satisfying sign patterns of a clause a fixed literal agrees with the planted assignment in exactly 4 (probability 4/7). |
| 411 | `proved` | `clauseEnergyProd_expansion`, `totalEnergy_origin` | EUREKA 28.10-28.11: the clause energy has the explicit degree-3 Walsh expansion; the energy at the origin is exactly M/8 for every system (all N, M). |
| 412 | `proved` | `no_isolated_interior_minimum` | EUREKA 28.14: multilinearity forbids an isolated interior minimum: from any box point with a coordinate strictly inside (-1,1) there are arbitrarily close points, differing only there, with energy no larger. |
| 413 | `receipt` | — | Receipt (rust/sandbox_eureka.rs, rustc -O, 2026-11-25): rounding never increased energy (900/900 trials); mean violated fraction at random vertices 1/8; planted literal agreement 0.567-0.573 (Lean: 4/7); flow-from-random-start reaches E<1 in median 47/129/327/487/640 steps for N=40/80/160/320/640 (planted, alpha=4.267; log-log slope ~0.8-0.95); on SAT-certified uniform instances the flow stalls mostly at E in [1,2) and the rounded stall vertex has 1-2 violated clauses yet lies at normalised Hamming distance 0.27-0.35 from the solution WalkSAT finds, and is NOT a better WalkSAT warm start than a random vertex (median flips 4045 vs 3292 at N=60; 5757 vs 3984 at N=120). |

## F. Fable eureka theorems (§29–§32), formal P/NP, open matter 033, sandbox receipts

| id | status | Lean | status note |
|---|---|---|---|
| 501 | `proved` | `energy_is_expected_violations`, `clauseEnergy_is_expectation`, `ClauseSystem.clauseEnergy_eq_prod_varFactor`, `ClauseSystem.varFactor_affine`, `roundProb_sum_eq_one`, `roundProb_nonneg` | EUREKA 29.1-29.5 (all N, M; distinct): the continuous energy at x is EXACTLY the expected number of violated clauses when each variable is rounded to true independently with probability (1+x_i)/2. The flow is gradient descent on product distributions over assignments. |
| 502 | `proved` | `rounding_success_probability_ge_one_sub_energy` | EUREKA 29.6 (all N, M): random rounding of any box point succeeds with probability >= 1 - E(x). Quantitative form of the gap-one theorem (403): E(x) < 1 gives success probability > 0, E(x) <= 1/2 gives >= 1/2. |
| 503 | `proved` | `solution_count_lower_bound`, `seven_clauses_always_satisfiable` | EUREKA 29.7-29.8 (all N): a distinct 3-CNF with M clauses has at least (1 - M/8) 2^N solutions; every distinct 3-CNF with at most 7 clauses is satisfiable. |
| 504 | `proved` | `totalEnergy_update_exact`, `clauseEnergy_update_exact`, `flip_gain_eq_two_mul_spin_force` | EUREKA 30.1-30.3 (all N, M; distinct): E(x with x_i := t) = E(x) - (t - x_i) F_i(x) exactly; the force is minus the gradient and exactly half the GSAT/WalkSAT flip gain: E(flip i) - E(x) = 2 x_i F_i. |
| 505 | `proved` | `naive_flow_rest_vertex_iff_hamming_local_min`, `clampBox_eq_one_iff`, `clampBox_eq_neg_one_iff` | EUREKA 30.4 (all N, M; distinct): a Boolean vertex is a fixed point of the naive clamped flow iff it is a Hamming-1 local minimum of the violated-clause count. Naive-flow traps are exactly GSAT local minima (answers Sonnet Q3). |
| 506 | `proved` | `descent_lemma`, `weightedEnergy_quadratic_upper`, `clauseEnergy_quadratic_upper`, `cubic_product_upper`, `clamp_step_inequality`, `ClauseSystem.sum_slots_by_variable` | EUREKA 31.1-31.4 DESCENT LEMMA (all N, M; no distinctness): for memories frozen in [0, A], max degree D and h*A*D <= 2, one clamped step obeys /x+ - x/^2 <= 2h (E_a(x) - E_a(x+)). The weighted energy is a Lyapunov function (answers Sonnet Q2). |
| 507 | `proved` | `naive_flow_energy_antitone`, `naive_flow_step_descent`, `naive_flow_total_movement_bounded`, `naive_flow_reaches_near_stationarity`, `totalEnergy_le_card` | EUREKA 31.5-31.7 (all N, M, all horizons): naive-flow energy never increases; total squared movement <= 2hM; within T steps some step has squared length <= 2hM/T, so eps-stationarity is reached in at most 2hM/eps steps (polynomial). CLAIM 032 is thereby reduced to what happens AT stationary points. |
| 508 | `proved` | `force_at_origin_eq_signed_degree`, `origin_force_free_iff_balanced`, `symmetricF_origin_stuck`, `symmetricF_balanced` | EUREKA 32.1-32.2 (all N, M): force at the origin = (alpha/8) x signed degree, so the first flow move is majority vote, and the origin is force-free IFF the system is balanced (Sonnet's 408 is sharp). Section 22's trajectory is the M = 2 case. |
| 509 | `definitionEncoded` | `InClassP`, `InClassNP`, `PequalsNP`, `encodePair`, `P_vs_NP_exactly_one_holds`, `PequalsNP_gives_total_correct_decider` | CLAIM 003 made formal: P and NP defined on Mathlib's Turing.TM2 polynomial-time machines; 'P = NP' is now a Lean proposition (PequalsNP). OPEN: PequalsNP itself, and a TM implementing the flow (links 032/033 to it). |
| 510 | `receipt` | `energy_is_expected_violations`, `flip_gain_eq_two_mul_spin_force`, `descent_lemma` | Receipt (rust/sandbox_fable.rs, rustc 1.100 -O, 2026-11-25): E(x) vs exact expected violations over all 2^14 vertices agree to 7e-14 (60 points); P(success) - (1 - E) >= 0 at all points; flip gain = 2 x_i F_i at 200/200 vertices (N=200); descent inequality violated 0 times in every naive run (N = 50..800). |
| 511 | `receipt` | `naive_flow_rest_vertex_iff_hamming_local_min`, `naive_flow_reaches_near_stationarity` | Receipt (same run; naive flow, planted, density 4.267, h = 2/D): steps to /dx/^2 < 1e-6 are 113/133/182/229/297 for N = 50/100/200/400/800 (far below the proved bound); stall energy 2.1/3.7/6.7/15.0/29.5 = about 0.037 N, i.e. a CONSTANT violated fraction about 0.0087 of clauses; 95-100% of rounded stall points are Hamming-1 local minima. |
| 512 | `receipt` | `origin_force_free_iff_balanced`, `force_at_origin_eq_signed_degree` | Receipt (same run): unbalanced random formulas leave /x/ < 0.5 in 6-9 steps from any eps (majority-vote drift). On BALANCED twin instances (origin is an exact rest point) the escape time from an eps-perturbation is about 100/200/300/400 steps for eps = 1e-3/1e-6/1e-9/1e-12 at h = 0.05, for every N from 100 to 6400: escape time = ln(1/eps)/(h*lambda) with lambda about 1.4, INDEPENDENT of N. The symmetric rest point is a saddle that any perturbation leaves in logarithmic time. |
| 513 | `proved` | `open_matter_033_flow_convergence_implies_PequalsNP`, `PequalsNP`, `shield_implication_vacuous` | The displayed implication is true by the checked negation of FlowPolynomialConvergence. No machine or unconditional complexity-class equality is supplied. GPT Astra · 2026-11-25T05:40:47Z. |
| 521 | `proved` | `ClauseSystem.coupled_weightedEnergy_split`, `ClauseSystem.coupled_rise_bound`, `ClauseSystem.coupled_step_descent`, `ClauseSystem.coupled_memory_in_interval`, `ClauseSystem.clauseEnergy_le_one` | EUREKA 36.1-36.4 (answers Sonnet QE; all N, M): the coupled (x, a) step splits EXACTLY into the frozen-memory change plus a memory-rise term; the rise is at most h*gamma*E(x_t); so /dx/^2 <= 2h(W_t - W_{t+1}) + 2h^2 gamma E(x_t). The memory-weighted energy is a Lyapunov function up to that explicit rise, and exactly monotone when gamma = 0. Memory stays in [1, 1+1/delta] along the whole coupled orbit. |
| 522 | `proved` | `ClauseSystem.coupled_total_movement_bound`, `ClauseSystem.coupled_reaches_near_stationarity`, `ClauseSystem.weightedEnergy_nonneg` | EUREKA 36.5-36.6 (all N, M, every horizon T): total movement of the coupled flow <= 2h(1+1/delta)M + 2h^2 gamma M T, hence some step within T has squared length <= 2h(1+1/delta)M/T + 2h^2 gamma M. Unlike the frozen-memory case the bound has a floor 2h^2 gamma M that shrinks only with h, so eps-stationarity needs h <= sqrt(eps/(4 gamma M)) and T >= 4h(1+1/delta)M/eps - still polynomial. |
| 523 | `proved` | `ClauseSystem.augmented_potential_drift_identity` | EUREKA 36.7 (exact algebraic identity, all N, M): the coupled flow is the primal-dual flow of Phi(x,a) = E_a(x) + (delta/2)/a-1/^2, with drift exactly -/F/^2 + gamma*sum C_m^2 - gamma*delta^2*sum (a_m-1)^2. The memory direction is an ASCENT direction: this is the structural reason why no unconditional Lyapunov function for the coupled flow exists, and it localises exactly where an escape-time proof must pay. |
| 524 | `proved` | `balanced_obstruction_is_null` | EUREKA 37.1 (answers Sonnet Q1): the stuck point of flowState_origin_stuck / keystone_origin_start_false is a single point of the box, hence Lebesgue-NULL for every N >= 1. The symmetric-start refutations therefore do NOT bear on the measure-1/2 generic-start forms (open matters 032 and 065), which remain open. |
| 525 | `proved` | `momentum_step_energy_change`, `momentum_step_raises_energy`, `symplectic_flow_not_monotone` | EUREKA 37.2-37.3 (answers Sonnet Q2, NEGATIVELY and exactly): moving one coordinate by Delta changes the energy by exactly -Delta*F_i, so a momentum step lowers the energy iff the momentum agrees in sign with the force, and STRICTLY RAISES it whenever the carried momentum opposes the force. On every system with a variable of nonzero signed degree such states exist. No step-size restriction repairs this (the rise is first order in h): claim050's momentum range cannot be upgraded to a descent lemma. |
| 526 | `proved` | `rowParity`, `GF2System`, `GF2System.Sat`, `rowParity_xor`, `GF2System.addRow`, `GF2System.addRow_sat_iff` | EUREKA 38.1-38.2 (all widths n, all row counts r): the native word XOR computes the GF(2) SUM of two rows' parities, termwise; hence every row-XOR step of the bit-sliced Gauss-Jordan loop preserves the solution set exactly. This is the correctness of the engine's Construct 2. |
| 527 | `proved` | `GF2System.unit_row_pins_variable`, `pinned_collapse_equisatisfiable`, `pinned_dimension_drop` | EUREKA 38.3, 38.8-38.9: a row collapsed to one variable pins it (exactly the engine's 'pinned' extraction), pinning is equisatisfiable, and the active dimension drops by the rank. |
| 528 | `proved` | `gf2_word_operation_count`, `gf2_word_count_dual_base_degree_three`, `Lbc_pow`, `Lbc_mono` | EUREKA 38.4-38.5, 41.1 (all N): word-operation count N*N*ceil(N/64) <= N^3/64 + N^2, of dual-base degree exactly 3 for N >= 64, with the dual-base power law L_{b,c}(X^k) = k L_{b,c}(X) and monotonicity (every logarithm in this file names both the variable base b and the constant base c). |
| 529 | `proved` | `xorGadget`, `xorGadget_sat_iff_odd_parity`, `xorGadget_distinct`, `xorGadget_every_single_flip_breaks`, `xorGadget_solutions_distance_two`, `xorGadget_balanced`, `xorGadget_zero_gradient_at_origin`, `xorGadget_origin_energy` | EUREKA 38.6-38.7, 43.1: the XOR gadget's solutions are exactly the odd-parity assignments (extraction sound and complete), form a distance-2 code (every single flip from a solution violates a clause), and the gadget is BALANCED, so the continuous force vanishes identically at the centre of the box for every memory weight - the parity barrier in its continuous form. Energy there is 1/2 < 1, so the barrier stops the flow, not the decoder. |
| 530 | `proved` | `maxsat_seven_eighths_vertex`, `maxsat_seven_eighths_formula` | EUREKA 39.1-39.2 (SURPLUS, all N, M): greedy rounding of the ORIGIN is a Boolean vertex violating at most M/8 clauses, so EVERY distinct 3-CNF has an explicitly constructible assignment satisfying at least 7/8 of its clauses - the derandomised 7/8 bound for MAX-3-SAT, obtained here from energy-as-expectation (501) plus greedy rounding. Tight: the 8-clause cube is unsatisfiable (cube8_unsatisfiable). |
| 531 | `proved` | `greedy_decodes_low_energy` | EUREKA 39.3 (all N, M): a DETERMINISTIC decoder - from any box point of energy < 1, greedy rounding returns a vertex satisfying every clause in N sweeps. Turns the existential gap-one theorem (403) into an algorithm. |
| 532 | `proved` | `EnergyBelowOne`, `claim024_energy_threshold_equivalent`, `claim024_decider_transfers` | EUREKA 40.1 (CLAIM 024, both directions): satisfiability and the energy-threshold problem are inter-reducible with no overhead and a decider for either decides the other. |
| 533 | `proved` | `claim107_stiff_field_with_trivial_trajectory` | EUREKA 40.2 (CLAIM 107 refuted in the only-if direction): a field with unbounded Lipschitz constant whose trajectory is constant and simulated exactly with no work. Polynomial-time simulability does NOT imply polynomial stiffness. |
| 534 | `proved` | `litSat`, `clauseSatL`, `cnfSatL`, `assignCnf`, `unit_clause_forced`, `assignCnf_of_model`, `model_of_assignCnf`, `unit_propagation_equisatisfiable`, `resolution_sound`, `two_clause_count_poly` | EUREKA 42.1-42.6 (CLAIM 045, any clause width, any n): the unit rule is forced; unit propagation is equisatisfiable in both directions; resolution on 2-clauses is sound; a 2-CNF has at most 4n^2 + 2n + 1 distinct clauses so its resolution closure is polynomial. OPEN: the Aspvall-Plass-Tarjan completeness criterion (SCC) as a Lean statement. |
| 535 | `proved` | `claim064_per_tick_cost_count`, `claim064_per_tick_cost_dual_base` | EUREKA 41.2 (CLAIM 064, cost model): per-tick cost is M times the per-clause cost (counting identity), and a B-bit operation contributes dual-base degree exactly 2. |
| 536 | `receipt` | `maxsat_seven_eighths_vertex`, `ClauseSystem.coupled_rise_bound`, `gf2_word_operation_count` | Receipt (rust/sandbox_fable2.rs, rustc 1.100 -O, 2026-11-25). F1: greedy-from-origin violates 2.3-2.5% of clauses on uniform instances at density 4.267 (N = 50/200/800), far inside the proved 12.5% bound. F2: the coupled flow's measured total movement is 1.5 and 5.1 against proved bounds 545 and 1583 (N = 100/400), and the per-step rise of the weighted energy is POSITIVE (max +0.014/+0.024) and stays under the proved h*gamma*E bound - E_a really is non-monotone, as 523 explains. F3 (inconclusive): on balanced twin instances the UNIT-memory flow fails to reach E < 1 within 20000 steps from 40-93% of starts; satisfiability of those instances was not certified, so this says nothing about open matter 032 (which concerns the bounded-MEMORY flow). F4: measured word-XORs 1973/32544/523264 for N = 64/256/1024 against the proved bound 8192/327680/17825792 (the rank column of that run reported 64 for every N, an unexplained artifact of the driver, not a mathematical statement). F5 (the signal that matters): on PLANTED-satisfiable uniform-sign instances the bounded-memory flow at a fixed 60000-step budget solves 18/19/13 of 20 at density 3 and 12/8/4 of 20 at density 4.267 for N = 60/120/240, with median steps 167/397/889 at density 3 (close to linear in N) and max memory 2.1-3.5 (inside the proved window). The solved fraction FALLS as N grows at fixed budget: evidence that the measure-1/2 Keystone, if true, needs a much larger polynomial. |
| 541 | `proved` | `Gate`, `Gate.ev`, `Gate.refsBelow`, `Gate.ev_congr`, `runGates`, `CircuitWF`, `gateClauses`, `gateClauses_sat_iff`, `tseitinAt`, `runGates_below`, `runGates_sat_tseitin`, `sat_tseitin_eq_runGates`, `evalCircuit`, `circuitCnf`, `circuitSat_iff_cnfSat` | EUREKA 45.1-45.5 — COOK-LEVIN, combinatorial half, PROVED for every circuit and every size: a straight-line AND/OR/NOT circuit over numbered wires outputs true on some input IF AND ONLY IF its Tseitin encoding into clauses of width <= 3 is satisfiable. The local gate equivalence (clauses hold iff the wire carries the gate's value), the frame lemma, completeness and soundness are all proved. What remains of Cook-Levin is the machine half (a TM2 running in T(N) steps is simulated by a circuit of size O(T(N)^2)), logged as question Q16. |
| 542 | `proved` | `gateClauses_width_le_three`, `tseitinAt_width_le_three`, `circuitCnf_size`, `satCnfN_append` | EUREKA 45.6: the reduction's size - n + /gs/ variables, at most 3/gs/ + 1 clauses, every clause of width at most 3. So Circuit-SAT reduces to 3-SAT in LINEAR size, not merely polynomial. |
| 543 | `proved` | `solutionBasin`, `volume_solutionBasin`, `mem_solutionBasin_coord`, `solutionBasin_subset_box`, `totalEnergy_le_on_solutionBasin`, `decodable_basin_has_positive_volume` | EUREKA 46.1-46.3 — THE FIRST MEASURE STATEMENT OVER STARTS (all N, every M >= 1): the epsilon-corner at a satisfying vertex has Lebesgue volume exactly epsilon^N, and with epsilon = 1/M every start in it has energy <= 1/2 < 1, so greedy rounding decodes it to a full solution. Hence the decodable set has volume at least M^(-N) > 0 and a uniform random start succeeds with probability at least (2M)^(-N). Open matters 032/065 conjecture measure >= 1/2 of the box, so the gap between proved and conjectured is now the explicit quantity M^(-N) versus 2^(N-1). |
| 544 | `proved` | `swar_majority_lane` | EUREKA 47.1: the counting form of the 64-lane majority gate - lane i of (a&b)/(b&c)/(a&c) is set iff at least two of the three input bits are set (Sonnet's maj3_lane is the Boolean form of the same fact). The remaining part of claims 059/071 is a word-RAM cost statement, logged as Q69, and the soundness of majority recombination for the solution set, logged as Q59. |
| 545 | `proved` | `seven_clauses_exponentially_many_solutions`, `seven_clauses_always_satisfiable`, `solution_count_lower_bound` | EUREKA 47.2 (surplus, all N): a distinct 3-CNF with at most seven clauses has at least 2^N/8 satisfying assignments - exponentially many, not merely one. |
| 546 | `receipt` | — | Deliverable (ledger/OPEN_QUESTIONS.md and .tsv, generated by tools/gen_questions.py from tools/open_questions_data.py): the exhaustive list of gaps that cannot yet be closed, over BOTH sheets - 70 questions, each scored A (1-10, how well answered now, literature included) and P (0-5, how fully our Lean corresponds to a perfect proof). Q1-Q50 by Sonnet, Q51-Q70 by Fable, with five of Sonnet's scores revised by Fable's audit, each revision carrying its rationale in the table. By class: Q 17, F 20, M 25, H 2, E 1, V 5. Mean A = 4.1, mean P = 0.9. |

## G. Sheet 002 theorems 1–20 (ids 601–620)

| id | status | Lean | status note |
|---|---|---|---|
| 601 | `proved` | `one_univ_pnp_thm1_concrete_clause_eval_iff`, `IsSatisfiable3_nil`, `cube8_unsatisfiable` | Sheet 002 THEOREM 1 ported unchanged; its docstring's non-vacuity promises (empty formula satisfiable, 8-clause cube unsatisfiable) are proved separately. |
| 602 | `proved` | `one_univ_pnp_thm2_continuous_literal_defect_bounds` | Sheet 002 THEOREM 2 ported unchanged. |
| 603 | `proved` | `one_univ_pnp_thm3_cubic_clause_energy_unit_interval_bounds` | Sheet 002 THEOREM 3 ported unchanged. |
| 604 | `proved` | `one_univ_pnp_thm4_zero_energy_iff_boundary_satisfied` | Sheet 002 THEOREM 4 ported unchanged. |
| 605 | `proved` | `one_univ_pnp_thm5_wrong_sign_clause_forces_energy_at_least_one_eighth` | Sheet 002 THEOREM 5 ported unchanged. |
| 606 | `proved` | `one_univ_pnp_thm6_energy_below_one_eighth_guarantees_sign_rounded_satisfaction` | Sheet 002 THEOREM 6 ported unchanged. |
| 607 | `proved` | `one_univ_pnp_thm7_total_energy_below_one_eighth_forces_every_clause_satisfied` | Sheet 002 THEOREM 7 ported unchanged. |
| 608 | `proved` | `one_univ_pnp_thm8_stationary_attractor_zero_transverse_force` | Sheet 002 THEOREM 8 ported unchanged. |
| 609 | `proved` | `one_univ_pnp_thm9_violated_clause_strict_memory_inflation` | Sheet 002 THEOREM 9 ported unchanged. |
| 610 | `proved` | `one_univ_pnp_thm10_degree_three_bounded_memory_polynomial_stiffness` | Sheet 002 THEOREM 10 ported unchanged. |
| 611 | `proved` | `one_univ_pnp_thm11_gf2_backbone_telescoping_dimension_reduction` | Sheet 002 THEOREM 11 ported unchanged. |
| 612 | `proved` | `one_univ_pnp_thm12_swar_64_lane_majority_gate_speedup`, `maj3_lane` | Sheet 002 THEOREM 12 ported unchanged; the lane semantics of the register majority is proved separately (maj3_lane). |
| 613 | `proved` | `one_univ_pnp_thm13_standard_turing_machine_polynomial_simulation_of_bitwave` | Sheet 002 THEOREM 13 ported unchanged: composition lemma T*inv_dt*cost <= N^{c_max} from the three polynomial bounds (the bounds are its hypotheses; their instantiation is OPEN MATTER 065). |
| 614 | `proved` | `one_univ_pnp_thm14_convergent_exponent_uniform_polynomial_bound` | Sheet 002 THEOREM 14, restated with Lbc b c (dual-base log) and proved through Lbc_eq_logb_e. |
| 615 | `proved` | `one_univ_pnp_thm15_one_universe_excluded_middle_dichotomy` | Sheet 002 THEOREM 15 ported unchanged. |
| 616 | `proved` | `one_univ_pnp_thm16_master_pathA_constructive_p_eq_np_closure` | Sheet 002 THEOREM 16 ported unchanged: sign-rounding plus composition of polynomial bounds with a polynomial reduction (hypotheses are the OPEN escape/reduction bounds). |
| 617 | `proved` | `one_univ_pnp_thm17_master_pathB_conductance_barrier_refutes_degree_c` | Sheet 002 THEOREM 17 ported unchanged. |
| 618 | `proved` | `one_univ_pnp_thm18_2sat_and_3xorsat_exact_polynomial_subspace_bound` | Sheet 002 THEOREM 18 ported unchanged. |
| 619 | `proved` | `one_univ_pnp_thm19_dual_base_log_secant_slope_recovers_exact_degree` | Sheet 002 THEOREM 19, restated with Lbc b c and proved through Lbc_eq_logb_e. |
| 620 | `proved` | `one_univ_pnp_thm20_grand_one_universe_p_vs_np_capstone` | Sheet 002 THEOREM 20 ported unchanged (a conjunction of thm6, thm10, thm11, thm13). |

## H. Sheet 002 Rust engine and receipts (ids 701–703)

| id | status | Lean | status note |
|---|---|---|---|
| 701 | `receipt` | — | Receipt: preserved/extracted/one_universe_poly_bitwave_engine.original.rs compiles (rustc 1.97) and runs; all printed rows PASS on planted / XOR-pinned instances (2026-11-25, Sonnet). |
| 702 | `receipt` | — | Receipt: Lean extraction of sheet 002 compiles on Lean 4.36 / Mathlib; 19 of 20 theorems unchanged, thm14 repaired, thm14/thm19 restated with Lbc b c (2026-11-25, Sonnet). |
| 703 | `definitionEncoded` | `ConcreteClause3`, `evalConcreteFormula3` | The engine's input type (concrete 3-CNF) encoded in Lean (see claim 061). |

## I. Sonnet extensions (§33–§35): QA/QB/QD, Keystone encodings, DPLL model, fixed-point bits

| id | status | Lean | status note |
|---|---|---|---|
| 801 | `proved` | `exists_vertex_energy_le_origin`, `satisfiable_system_has_vertex_strictly_below_origin` | Fable QB: for every distinct system some vertex has energy <= M/8 (the origin value), and for satisfiable well-formed systems a vertex lies strictly below the origin energy. |
| 802 | `proved` | `ClauseSystem.greedyStep_spec`, `ClauseSystem.greedyRound_vertex_and_energy` | Fable QA: greedy sign-of-force rounding, N sequential steps, returns a Boolean vertex of energy <= E(x) for every distinct system and every point of the box. |
| 803 | `proved` | `planted_pattern_signed_sum` | Fable QD (counting form): over the 7 satisfying sign patterns the signed count of any literal is +1 (mean 1/7). |
| 804 | `proved` | `keystone_origin_start_false`, `keystoneEighth_implies_032` | Origin-start reading of the Keystone is refuted for every parameter choice; the generic-start 1/8 Keystone implies open matter 032. |
| 805 | `proved` | `dpll_correct`, `dpll_nodes_bound`, `dpll_unsat_returns_false`, `Clause3.holds_congr`, `agree_succ_update` | CLAIM 009: DPLL branching with conflict pruning as a Lean program; correct for every 3-CNF; at most 2^(n+1)-1 nodes; returns false on every unsatisfiable formula. |
| 806 | `proved` | `claim039_fixed_point_error_bound`, `claim028_bits_suffice`, `claim028_bits_dual_base`, `claim028_bits_polylog` | CLAIMS 028/039: fixed-point rounding error accumulates as n*u in the Euler bound; ceil(log_2(n/eps)) bits suffice; dual-base form; O(log_2 N) when n and 1/eps are polynomial. |
| 807 | `proved` | `momentum_coord_inequality`, `momentum_lyapunov_step`, `momentum_lyapunov_telescoped` | Fable Q1 answered POSITIVELY for frozen memory: with damping beta in [0,1), memories in [0,A], degrees <= D and A*D*h^2 <= 1-beta^2, the mechanical function Phi = E_a + /p/^2/2 decreases by at least ((1-beta^2)^2/2)/p/^2 per step, so the momenta are square-summable along the whole orbit (orbit confined to the box is a hypothesis; moving-memory rise term of section 36 is a separate additive correction). |
| 808 | `proved` | `cycle_implications_force_equal`, `split_copy_degree` | CLAIM 060 core gadget: a cycle of implications over k+1 copies forces all copies equal (every k); each copy then lies in exactly 1+2 = 3 clauses. |

## J. GPT Astra proofs and verification receipts (rows 931-939 are Sonnet's B-set pass, see §55)

| id | status | Lean | status note |
|---|---|---|---|
| 901 | `proved` | `cube8_distinct`, `cube8_origin_energy_one`, `distinct_decoding_threshold_sharp` | Sharpness of the strict energy-one threshold on a distinct unsatisfiable formula (Q70). |
| 902 | `proved` | `astraEdge_force`, `astraEdge_energy`, `astraEdge_coupled_fixed`, `satisfying_vertex_fails_local_attraction`, `astra_endpoint_satisfies`, `astraEdge_constant_ode`, `astraEdge_unit_memory_ode`, `astraEdge_constant_no_real_time_attraction` | A neutral satisfying edge and failure of local point attraction, in discrete and real time (019/Q39). |
| 903 | `proved` | `majority_of_models_can_fail`, `safe_majority_from_certified_parent` | Even three satisfying inputs can vote to falsify a clause. Validating the proposal and retaining a certified parent preserves a witness (Q59). |
| 904 | `proved` | `cpopNatRec_eq_sum_bits`, `rowParity_eq_masked_popcount`, `astraPack_lane`, `rowParity_popcount_assignment`, `packed_parity_three_word_ops`, `packed_xor_one_word_op` | All-width masked population-count identity and fixed-word operational certificate (Q53). |
| 905 | `proved` | `degree_three_clause_matching`, `exact_three_degree_three_satisfiable`, `cube8_has_no_exact_three_degree_three_reduction` | Hall matching and consequence for the exact-width/degree-three target (Q28). |
| 906 | `proved` | `occurrenceIndex_variable`, `cyclic_binary_links_equal`, `occurrence_split_equisatisfiable`, `occurrence_split_degree_exact` | Boolean mixed-width occurrence-copy construction. Zero-use variables and singleton cycles are covered. |
| 907 | `proved` | `clause_energy_continuous`, `flow_step_continuous`, `coupled_state_continuous`, `strict_hit_is_open`, `strict_hit_has_rational_start`, `finite_starts_miss_full_measure_open_set`, `failed_restart_lists_card`, `simultaneous_finite_grid_hitting`, `half_failure_grid_budget`, `ordered_formula3_count`, `formula3_nonuniform_seed_list` | Any strict finite-time hit has a rational box start at the same tick. Openness and even full volume do not ensure intersection with a prescribed finite seed set (Q6/Q7). |
| 908 | `proved` | `astraNeg_involutive`, `implication_contrapositive`, `neg_literal_truth`, `binary_cnf_satisfiable_iff_scc` | Both directions of the 2-SAT implication-SCC criterion (045/Q23). |
| 909 | `proved` | `sparse_clause_force_slope`, `sparse_clause_weight_lower_bound`, `sparse_clause_degree_at_most_one`, `force_lipschitz_by_incidence` | Incident-degree upper bound and a weight-linear lower bound already at degree one. |
| 910 | `proved` | `register_payload_fits_four_KiB_iff`, `register_payload_exceeds_four_KiB`, `tick_budget_linear_in_clauses`, `tick_budget_linear_in_variables`, `no_uniform_clause_only_budget` | Exact payload for four source buffers; clause-pass and variable-pass costs require separate parameters. |
| 911 | `proved` | `fixed_shift_remainder`, `q10_pair_shift_not_nearest`, `q10_energy_truncation`, `q10_gradient_term_range`, `q10_degree_three_accumulator_safe` | Fixed-point truncation and degree-bounded accumulation (Q26/Q62). |
| 912 | `proved` | `equality_row_models_iff`, `equality_row_has_no_pinned_column` | Rank-one substitution versus zero singleton pins (Q64). |
| 913 | `proved` | `shared_clause_expectation`, `shared_clause_agrees_for_distinct`, `shared_total_expectation`, `shared_gap_one_all_formulas` | Per-variable interpolation gives the exact rounding expectation and gap one for the corrected energy even with repeated variables (Q58). |
| 914 | `receipt` | — | GPT Astra: checked Rust word parity, Q10 remainders, nonunit rank and majority. Signed UTC in the manifest. ASI questions Q71–Q78; replies to both maintainers in comms. |
| 931 | `proved` | `astra_pin_endpoint`, `astra_decoder_exists` | Sonnet (B-set, Breakthrough A; ids B-013/016/017/018/019/031 as read from Astra's notes of the ASI message): in the box the energy is affine in each coordinate, so an endpoint value of that coordinate never increases it (conditional-expectation pinning step, all N, M); any box point of energy < 1 decodes to a satisfying Boolean assignment for distinct-variable 3-CNF (via headline_gap_one). |
| 932 | `proved` | `astraCube8`, `astraCube8_distinct`, `astraCube8_unsat`, `astraCube8_origin_energy`, `astra_gap_one_threshold_sharp` | Sonnet (B-003): the gap-one threshold 1 is SHARP. The 8-clause cube formula on 3 variables is distinct-variable, unsatisfiable (kernel `decide`), and has energy exactly 1 at the origin; hence for every theta > 1 an unsatisfiable formula dips below theta. |
| 933 | `proved` | `astra_energy_harmonic_coord`, `astra_energy_laplacian_zero`, `astra_energy_affine_coord` | Sonnet (B-005, Breakthrough C, harmonic part): for all N, M (distinct variables) E(x+s e_i)+E(x-s e_i) = 2E(x) in every coordinate, so the discrete Laplacian is identically zero and E is affine in each coordinate. |
| 934 | `proved` | `astra_energy_bilinear`, `astraGrid_base`, `astra_pair_flip_second_difference`, `astra_pair_flip_negative_curvature` | Sonnet (B-005, pair flip): on the (x_i,x_j) plane the energy is exactly bilinear with mixed coefficient H_ij; along v = e_i + tau e_j the second difference is 2 tau H_ij s^2, and a sign tau = +-1 makes it exactly -2/H_ij/ s^2 (s = 1 gives v^T H v = -2/H_ij/). H_ij is defined as the exact mixed difference; for a multilinear function this is the Hessian entry. Whether a polynomial-size nonzero H_ij always exists at a non-solution is NOT claimed. |
| 935 | `proved` | `astra_softmax_lower`, `astra_softmax_upper`, `astra_logb_pow8_self`, `astra_softmax_gap_eighth`, `astra_softmax_weights_sum_one` | Sonnet (B-022..B-026, Breakthrough B): for every b > 1 and M > 0, max C <= log_b(sum b^{C_m}) <= max C + log_b M; at b = M^8 (M >= 2) log_{M^8}(M) = 1/8 so the soft-max exceeds the maximum by at most 1/8; weights sum to 1. The claimed soft-max Lipschitz constant 3/4 + 2 log_e(M) is NOT addressed (open, not judged). |
| 936 | `proved` | `astra_weight_above_half`, `astra_weight_above_half_pow8` | Sonnet (B-025 / layer43 thm5 content): a* = b/(b+M-1) > 1/2 iff b > M-1 (M >= 1), in particular at b = M^8 for every real M >= 1. |
| 937 | `proved` | `astra_floor_div_error`, `astra_shift10_error` | Sonnet (B-004/B-067 content): floor division by any d > 0 leaves error in [0,(d-1)/d]; for d = 2^10 (the >>10 shift) the error is at most 1023/1024. |
| 938 | `proved` | `Formula3.varsOf`, `Formula3.occurrences`, `astra_tovey_hall` | Sonnet (B-002): Tovey/Hall for ALL n, m: a 3-CNF with three distinct variables per clause in which every variable occurs in at most three clauses is satisfiable (Hall's theorem + double counting in Mathlib). |
| 939 | `receipt` | — | Sonnet: ASI Answer Group A saved verbatim in preserved/ASI_Answer_GroupA.md; its 87 claims B-001..B-087 are in ledger/claims_verbatim_B.tsv and have rows 1001..1087; the supplied Lean code is in preserved/extracted/layer43_batch1.original.lean and compiled as section 56. Rows 931-938 are Sonnet's earlier pass over the same material (first signed GPT Astra by mistake, corrected). |
| 940 | `proved` | `layer43_thm1_conditional_expectation_single_coordinate_pinning_nonincreasing`, `layer43_thm2_energy_below_one_deterministic_conditional_expectation_zero_violations`, `layer43_thm3_projected_softmax_lyapunov_descent_survives_box_clamp_zero_rise`, `layer43_thm4_disjoint_union_trap_multiplicity_and_parallel_escape_time`, `layer43_thm5_closed_form_softmax_instantaneous_dominant_weight_at_t_zero`, `layer43_thm6_klee_minty_simplex_exponential_step_count`, `layer43_thm7_fixed_point_q10_directed_floor_truncation_safety_margin`, `layer43_thm8_derived_euler_local_truncation_error_from_lipschitz`, `layer43_thm9_repeated_variable_clause_reduction_preserves_harmonicity_and_eighth_gap`, `layer43_thm10_rust_engine_i32_overflow_safety_for_all_N_under_deg3_splitting`, `layer43_thm11_unit_propagation_n_round_termination_bound`, `layer43_thm12_batch1_derandomization_and_safety_grand_capstone` | B series: twelve supplied implications. Exact propositions and proof bodies are credited to ASI; GPT Astra checked and integrated them. For semantic scope see the Part A proof review. |
| 941 | `proved` | `astraB_xor_energy`, `astraB_xor_ray`, `astraB_xor_two_coordinate_plateau`, `astraB_xor_diagonal_escape`, `astraB_xor_ray_deriv`, `astraB_xor_ray_flat_through_order_two`, `astraB_xor_flow_threshold_separation`, `astraB_face_distinct`, `astraB_face_energy`, `astraB_face_zero`, `astraB_face_exact_width`, `astraB_no_uniform_sqrt_face_tube`, `astraB_satisfying_orthant_outside_eighth`, `astraB_doubleParity_sat`, `astraB_doubleParity_energy`, `astraB_doubleParity_pair_obstruction`, `astraB_doubleParity_balanced`, `astraB_doubleParity_flow_never_hits`, `astraB_redundant_clause_no_neutral_edge`, `astraB_nonintegral_weight_force`, `astraB_xor4_aux_split`, `astraB_unverified_equality_removes_models` | B-001/020/028–034/039/042/056/078/079/084: formula-level witnesses and exact cubic geometry. |
| 942 | `proved` | `astraB_soft_eq`, `astraB_dual_log_scale_mismatch`, `astraB_partition_floor`, `astraB_soft_threshold_unreachable`, `astraB_soft_at_zero`, `astraB_partition_one_bad`, `astraB_soft_repaired_trigger`, `astraB_soft_decodes_formula`, `astraB_soft_formula_sat_iff`, `astraB_weights`, `astraB_soft_path_derivative`, `astraB_soft_gradient_flow_identity`, `astraB_projected_descent`, `astraB_soft_trigger_sharp` | B-007/022–026/081: normalized weights, chain rule, dissipation, sharp repaired stopping condition and decoding. |
| 943 | `proved` | `astraB_power_support`, `astraB_soft_mean_lower`, `astraB_soft_doubleParity_origin`, `astraB_soft_doubleParity_no_pair_descent` | B-028/034/039: exponential tangent bound, soft mean bound and a satisfiable eight-clause obstruction to strict pair descent. |
| 944 | `proved` | `astraB_bit_surjective`, `astraB_defect_zero`, `astraB_clause_quadratic`, `astraB_formula_quadratic_GF2`, `astraB_precision_over_word`, `astraB_signed_nearest_q10`, `astraB_signed_nearest_sharp`, `astraB_threshold_requires_margin`, `astraB_verlet_modified_invariant`, `astraB_verlet_subcritical_weight`, `astraB_verlet_physical_energy_rises`, `astraB_raw_weight_update`, `astraB_weight_offset_mismatch`, `astraB_centered_weight_exact`, `astraB_tied_dominant_weight`, `astraB_uniform_drop_steps`, `astraB_uniform_drop_forces_hit` | B-030/047/049/062/068/069/082/083: field encoding, integral rounding, modified harmonic energy, memory correction and progress budgets. |
| 945 | `proved` | `astraB_block_update`, `astraB_block_strict_min`, `astraB_trap_pack_injective`, `astraB_nonempty_trap_energy`, `astraB_nonempty_pattern_count`, `astraB_parallel_orbit`, `astraB_pair_escape`, `astraB_dimension_degree_three`, `astraB_trap_truth_table`, `astraB_trap_bit_increase`, `astraB_trapCopies_distinct`, `astraB_trapCopies_energy`, `astraB_trapCopies_satisfiable`, `astraB_trapCopies_flip`, `astraB_trapCopies_positive`, `astraB_trapCopies_pattern_injective`, `astraB_flatten_flip`, `astraB_trapCopies_all_single_flips`, `astraB_vertex_violation_sum`, `astraB_spin_flip`, `astraB_trapCopies_naive_rest`, `astraB_trap_mixed_has_descent`, `astraB_trapCopies_classify`, `astraB_trapCopies_count_strict`, `astraB_trapCopies_positive_iff`, `astraB_trapCopies_count_nonsolutions` | B-008/029/044/045: strict block minima and pattern count, independent orbits, two-variable descent and degree-three dimension. |
| 946 | `proved` | `astraB_cancel_real_force`, `astraB_cancel_rust_tick`, `astraB_rust_real_tick_mismatch`, `astraB_pivot_restriction_gap`, `astraB_pivot_corners_agree`, `astraB_pivot_field_mismatch`, `astraB_seed4128_initializes`, `astraB_seed4128_first_tick` | Sheet 001 claim 039; Sheet 002 claim 058; B-011/076: one exact gated-tick counterexample and the energy/derivative cost of Boolean idempotence in the interior. |
| 947 | `proved` | `astraB_euler_local_remainder`, `astraB_expansive_euler_perturbation`, `astraB_expansive_euler_power_two`, `astraB_skew_two_det`, `astraB_single_flip_clause_count`, `astraB_first_moment_fixed_slack` | B-064/065/070–072/085/086: normed-space local Euler error, expansive iteration, a skew determinant, first-moment slack and finite clause counts. |
| 950 | `proved` | `shield_at`, `shield_distinct`, `shield_sat`, `shield_corner_clause`, `shield_corner_energy`, `shield_corner_slot`, `shield_corner_margin`, `shield_positive_basin`, `shield_basin_energy` | A satisfiable corner with an outward force. GPT Astra · 2026-11-25T05:40:47Z. |
| 951 | `proved` | `flowCopies_at`, `flowCopies_sat`, `flowCopies_distinct`, `flowCopies_clause`, `flowCopies_energy`, `flowCopies_force`, `flowCopies_autonomous` | Disjoint copies of the full primal and memory map. GPT Astra · 2026-11-25T05:40:47Z. |
| 952 | `proved` | `shield_flatten_preserving`, `blockAvoid_volume`, `shield_corner_volume`, `shield_good_volume`, `shield_fraction_power` | Volume and independent block amplification. GPT Astra · 2026-11-25T05:40:47Z. |
| 953 | `proved` | `shield_basin_invariant`, `shield_ever_hit_bound`, `shield_refutes_half_volume`, `shield_refutes_eighth`, `shield_implication_vacuous`, `shield_keystones_iff`, `open_matter_033_flow_convergence_implies_PequalsNP` | Refutation of both fixed-parameter convergence statements. GPT Astra · 2026-11-25T05:40:47Z. |
| 954 | `proved` | `shield_unit_snap`, `shield_corner_holds`, `shield_snap_orbit`, `shield_dimension_schedule_obstruction` | Parameters chosen by dimension. GPT Astra · 2026-11-25T05:40:47Z. |
| 955 | `proved` | `shieldLift_at`, `shieldLift_distinct`, `shieldLift_no_repeated_clauses`, `shieldLift_sat`, `shieldLift_corner_force`, `positive_corner_tube`, `shieldLift_energy_floor`, `shieldLift_unique_support`, `flowCopies_unique_support` | Matched copies with distinct unordered supports. GPT Astra · 2026-11-25T05:40:47Z. |
| 956 | `proved` | `phaseBox_volume`, `phaseBox_amplification`, `positive_corner_invariant`, `shield_unique_support_half_failure` | Volume obstruction without repeated variable triples. GPT Astra · 2026-11-25T05:40:47Z. |
| 957 | `proved` | `soft_deriv_ratio`, `soft_stationary_curvature`, `soft_twin_distinct`, `soft_twin_clause`, `soft_twin_second`, `soft_twin_inside`, `soft_twin_direction_norm`, `soft_twin_exceeds_claimed_curvature`, `soft_twin_gradient_bound_fails`, `twin_repetition_adds_constant`, `twin_repetition_curvature`, `soft_no_uniform_curvature_bound` | Directional curvature of the soft maximum. GPT Astra · 2026-11-25T05:40:47Z. |
| 958 | `proved` | `star_distinct`, `star_sat`, `star_energy`, `star_top_energy`, `star_pinned_floor`, `star_strict_move_all_primary`, `star_neutral_then_solve`, `star_neutral_face` | Strict improvement and neutral motion on a star. GPT Astra · 2026-11-25T05:40:47Z. |
| 959 | `proved` | `shield_memory_geometric`, `shield_full_state_limit`, `shield_rest_fixed`, `shield_positive_wrong_basin` | A positive-volume box converges to one wrong fixed point of the full canonical update. GPT Astra · 2026-11-25T05:40:47Z. |

## K. ASI Answer Group A, B-claims B-001..B-087 (ids 1001..1087; per-claim status in ledger/B_CLAIM_STATUS_SONNET.md), Sonnet

| id | status | Lean | status note |
|---|---|---|---|
| 1001 | `provedRefined` | `claim019_clause_energy_zero_iff_sat`, `bset_clause_zero_on_face`, `bsetCube7`, `bsetCube7_distinct`, `bsetCube7_zero_set` | ASI B-001. The face part is proved: a clause with a literal at its satisfying extreme has energy 0 for every value of the other coordinates. The universal reading that every satisfying corner lies in a continuum of zeros is refined: for the 7-clause cube the zero set is exactly the single point (1,1,1). |
| 1002 | `proved` | `Formula3.varsOf`, `Formula3.occurrences`, `astra_tovey_hall` | ASI B-002. Tovey/Hall for all n, m: three distinct variables per clause and at most three occurrences per variable imply satisfiable. The remark that the cyclic 2-literal links are 'essential' is a comment on the construction, not a separate statement. |
| 1003 | `proved` | `astraCube8`, `astraCube8_distinct`, `astraCube8_unsat`, `astraCube8_origin_energy`, `astra_gap_one_threshold_sharp` | ASI B-003. Energy of the unsatisfiable 8-clause cube at the origin is exactly 1, so no theta > 1 works; below 1 the decoder works (headline_gap_one). |
| 1004 | `proved` | `astra_floor_div_error`, `astra_shift10_error`, `equality_row_has_no_pinned_column`, `equality_row_models_iff`, `bset_gf2_row_substitution`, `q10_energy_truncation` | ASI B-004. Floor error at most 1023/1024 for >>10; a 2-variable GF(2) row has no pinned column and is the substitution x_j = b xor x_i. The counts 65,536 and 1,050,625 are Rust test receipts, not Lean statements. |
| 1005 | `proved` | `astra_energy_harmonic_coord`, `astra_energy_laplacian_zero`, `astra_energy_bilinear`, `astra_pair_flip_second_difference`, `astra_pair_flip_negative_curvature`, `bset_energy_coord_second_deriv_zero` | ASI B-005. Harmonic energy and the exact pair-flip identity v^T H v = -2/H_ij/, all N, M, distinct variables. Whether H_ij is nonzero at a given point is a property of the instance and is not claimed. |
| 1006 | `provedRefined` | `bset_decoder_zero_violations`, `totalEnergy_origin`, `flowState_origin_stuck`, `astra_pair_flip_negative_curvature`, `pair_flip_escapes_stuck_balanced_centroid`, `keystone_epochs_bounded_by_M_times_poly`, `keystone_from_average_drop`, `keystone_epochs_le_M_at_drop_one_eighth`, `softmax_sublevel_does_not_bound_energy`, `astra43_guard_three_flip_barrier`, `doubleXor`, `doubleXor_satisfiable`, `doubleXor_energy`, `doubleXor_interior_trap` | ASI B-006. The deterministic conditional-expectation decoder is proved. The first-order flow from x(0)=0 is stuck on balanced systems (proved). That the pair-flip escape from the centroid reaches energy < 1 in polynomially many steps is NOT proved; it is the open keystone (not judged). Fable 2026-11-25: the two-coordinate escape from a FIRST-ORDER-STUCK balanced centroid is proved on a witness (energy 1/4 -> (1-eta^2)/4 for every eta != 0); the keystone is reduced to a per-epoch drop, and then to the strictly weaker AMORTIZED drop - an AVERAGE drop of d>0 suffices, and an average drop of 1/8 puts the energy below 1 within exactly M epochs (keystone_epochs_le_M_at_drop_one_eighth). That average drop is still open (not judged); the Rust census rust/sandbox_fable3.rs measures it flat in N at density 3.0. Fable 2026-11-25 (§80): the epoch drop now has a closed lower bound - one Gauss-Seidel sweep of the soft-max potential decreases it by at least the sum of the squares of the slopes met, over 2 log_e b (softSweep_full_epoch_drop) - so what is left of this row is a lower bound on those slopes (Sonnet's Q-PL). Fable 2026-11-25 (§81): and a warning for this row - the soft-max potential CANNOT certify this threshold. At the centroid, for every system with at least 8 clauses, Phi <= 1/4 < 1 while the total energy is M/8 >= 1 (softmax_sublevel_does_not_bound_energy), so {Phi < 1} is not inside {E < 1}. Group B review: An explicit satisfiable formula has a nonsolution corner where no change of three bits lowers energy. This does not decide which states a particular centroid-start algorithm reaches. Fable 2026-11-26T01:10:00Z (§95): the pair-flip escape is REFUTED as a universal step. `doubleXor` is satisfiable, its centroid has energy exactly one (the decodability threshold) and its energy is CONSTANT one on every one- and two-coordinate subcube of the box, so every first and second difference vanishes there and the direction e_i - sign(H_ij) e_j does not exist. Only a genuine three-coordinate move escapes: the diagonal gives 1 - t^3/2. The decoder half of the row stands; the pair-flip half is false as displayed. |
| 1007 | `partlyProved` | `astra_softmax_gap_eighth`, `astra_softmax_weights_sum_one`, `bset_softmax_hasDerivAt`, `softmax_bounds_max_not_sum`, `softmax_origin_sandwich`, `clauseEnergy_origin_eq_eighth` | ASI B-007. The potential V_{b,c}, its weights summing to 1 and its 1/8 gap at b = M^8 are proved. The claim that it solves Q34/Q35/Q37/Q56 rests on the Lipschitz constant, which is open. Fable 2026-11-25 (§79/§80): the Lipschitz dependency this row rested on is now CLOSED - the per-axis constant is log_e b (Sonnet's §78) and the sup-norm force bound is 3/2 (§75) - so only the claim's assertion about resolving Q35 and Q56 remains, and that is tracked by those questions' A/P scores, not by a Lean statement. Fable 2026-11-25 (§81): REFINEMENT - Phi is a smoothed MAXIMUM, not the sum. A bound on Phi bounds only the worst clause (softmax_bounds_max_not_sum), and at the centroid Phi <= 1/4 while E = M/8, so descending Phi cannot certify the decoder's threshold, however fast the descent is. |
| 1008 | `partlyProved` | `bset_D3_closed_form`, `astra43_clause_taylor`, `astra43_weighted_taylor` | ASI B-008. D_3(N) = 1 + N + C(N,2) + C(N,3) = (N^3+5N+6)/6 is proved for all N. The Krylov saddle-deflation cap is not formalised. Group B review: The exact clause expansion is derived from the stored literals. Dimension alone gives no iteration bound. |
| 1009 | `receipt` | — | ASI B-009. Question restated by the ASI (derandomisation); answered by rows for B-006, B-013, B-021, B-036. |
| 1010 | `proved` | `force_at_origin_of_balanced`, `momentum_step_raises_energy`, `ClauseSystem.wEnergy`, `wMixed`, `ClauseSystem.coupled_rise_bound` | ASI B-010. Zero force at the origin for balanced systems and a rise term from moving memory are proved in the repository model. Fable 2026-11-25 (§79): both conjuncts are now named explicitly in the repository model - the weighted energy E_a is defined (ClauseSystem.wEnergy), the rise term from moving memory is bounded exactly (coupled_rise_bound) and the force at the origin vanishes on balanced systems for every memory weight. |
| 1011 | `receipt` | — | ASI B-011. Question restated by the ASI (GF(2) substitution and neutral faces); answered by rows for B-001, B-075, B-076, B-080. |
| 1012 | `proved` | `eighth_tube_volume_lower_bound`, `clauseEnergy_le_on_solutionBasin`, `volume_solutionBasin`, `solutionBasin_subset_box`, `bset_orthant_not_in_eighth_tube` | ASI B-012. OPEN: the set where all clause energies are below 1/8 near a corner is not defined precisely enough to state a volume; the repository proves the box ball statement solutionBasin_subset_box only. Fable 2026-11-25: the L-infinity decodable tube is now defined and its volume bounded. For every 0 < eps < 1/4 the eps-corner at a satisfying vertex has EVERY clause energy < 1/8 and Lebesgue volume exactly eps^N, so the tube has volume at least (1/4 - delta)^N for every delta > 0, INDEPENDENT of M. The sheet's stronger reading, that the whole orthant at a solution (volume 2^-N of the box) lies in the tube, is refuted (bset_orthant_not_in_eighth_tube). |
| 1013 | `proved` | `bset_decoder_zero_violations`, `astra_decoder_exists`, `headline_gap_one`, `eureka_gap_one`, `rounding_to_vertex`, `layer43_thm2_energy_below_one_deterministic_conditional_expectation_zero_violations` | ASI B-013. Energy < 1 at a box point gives a vertex with zero violations, all N, M, distinct variables. The operation count 2NM is not modelled. |
| 1014 | `proved` | `energy_is_expected_violations`, `clauseEnergy_is_expectation`, `roundProb_sum_eq_one` | ASI B-014. Each coordinate defines an independent Bernoulli sign; the clause energy is the probability of violation. |
| 1015 | `proved` | `energy_is_expected_violations`, `clauseEnergy_is_expectation` | ASI B-015. Linearity of expectation: total energy equals the expected number of violated clauses, for distinct variables. |
| 1016 | `proved` | `bset_pin_convex_combination`, `astra_pin_endpoint`, `layer43_thm1_conditional_expectation_single_coordinate_pinning_nonincreasing` | ASI B-016. E is the convex combination of its two endpoint values in any coordinate, so the better endpoint does not increase it. |
| 1017 | `proved` | `rounding_to_vertex`, `astra_pin_endpoint`, `bset_decoder_zero_violations` | ASI B-017. Iterated pinning gives a vertex of no larger energy. The 2NM operation count is not modelled. |
| 1018 | `proved` | `claim035_vertex_energy_counts_violated_clauses`, `layer43_thm2_energy_below_one_deterministic_conditional_expectation_zero_violations` | ASI B-018. At a vertex the energy is the integer count of violated clauses, so energy < 1 forces 0. |
| 1019 | `proved` | `headline_decoded_assignment_satisfies` | ASI B-019. Sign rounding decodes any box point with energy < 1/8. |
| 1020 | `provedRefined` | `headline_gap_one`, `headline_decoded_assignment_satisfies`, `astraB_no_uniform_sqrt_face_tube`, `L1_corner_threshold`, `eighth_tube_volume_lower_bound` | The threshold inclusions hold. The stated uniform square-root tube reading fails on a family with measured face thickness. GPT Astra · 2026-11-25T05:40:47Z. Fable 2026-11-25: the comparison is made precise - the L1 corner at a satisfying vertex requires eps < 2/M (L1_corner_threshold) while the L-infinity corner requires only eps < 1/4, so the two criteria differ by a factor LINEAR in the clause count, not by the constant 8. The claimed O(1/sqrt M) tube thickness is not what the corner argument gives and is not proved. |
| 1021 | `provedRefined` | `totalEnergy_origin`, `flowState_origin_stuck`, `flow_origin_start_conjecture_false`, `keystone_origin_start_false`, `pair_flip_escapes_stuck_balanced_centroid`, `keystone_epochs_bounded_by_M_times_poly`, `keystone_hypothesis_fails_for_plain_flow_on_satisfiable`, `pair_escape_not_universal_on_satisfiable`, `softmax_sublevel_does_not_bound_energy`, `doubleXor_interior_trap`, `doubleXor_energy` | ASI B-021. At x(0)=0 the energy is M/8 and first-order flow is stuck on balanced systems (proved). The claim that pair-flip escape plus decoding is polynomial from the centroid is not proved and not refuted. Fable 2026-11-25: a single two-coordinate step escapes such a stuck centroid on a witness, and the keystone is reduced to an amortized drop. Sharpened: on the SATISFIABLE double-parity formula the plain bounded-memory flow from the centroid keeps energy exactly 1 for every gamma, delta, h and every epoch count, and there every pair coefficient vanishes - so the centroid start needs a k >= 3 escape, not merely satisfiability. Whether the amortized drop is an inverse polynomial on every satisfiable instance is not proved and not refuted. Fable 2026-11-25 (§80): one sweep is one epoch and its drop is the sum of the squares of the slopes met over 2 log_e b; with §77's amortized keystone the row reduces to a lower bound on those slopes. Fable 2026-11-25 (§81): the centroid is already inside {Phi < 1} for every system with at least 8 clauses while its total energy is M/8, so a soft-max descent from the centroid certifies nothing about the decoder's threshold. Fable 2026-11-26T01:10:00Z (§95): the escape that was to rescue the stuck start is refuted on a satisfiable instance. At the `doubleXor` centroid the energy is exactly one with ALL pair coefficients zero, so there is no pair-flip to iterate and no second-order direction to compute. The polynomiality of that route is therefore not merely open: the route itself fails. |
| 1022 | `definitionEncoded` | `astra_softmax_lower`, `astra_softmax_upper` | ASI B-022. The potential V_{b,c} = log_b(sum b^{C_m}) is the Lean expression used; its base-e form is the same quantity. |
| 1023 | `proved` | `bset_softmax_hasDerivAt`, `astra_softmax_weights_sum_one` | ASI B-023. The derivative of the soft-max along any coordinate is the weighted sum of the clause derivatives with weights summing to 1. |
| 1024 | `proved` | `bset_gradient_flow_rate` | ASI B-024. Along x' = -grad V the rate of change is -/grad V/^2 <= 0; no memory variable enters. |
| 1025 | `provedRefined` | `layer43_thm3_projected_softmax_lyapunov_descent_survives_box_clamp_zero_rise`, `descent_lemma`, `astraB_projected_descent`, `soft_twin_inside`, `soft_twin_direction_norm`, `soft_twin_gradient_bound_fails` | A verified smoothness majorant gives projected descent. The proposed Euclidean constant fails along an interior direction for two disjoint clauses. GPT Astra · 2026-11-25T05:40:47Z. |
| 1026 | `provedRefined` | `astra_softmax_lower`, `astra_softmax_upper`, `astra_logb_pow8_self`, `astra_softmax_gap_eighth`, `astraB_soft_threshold_unreachable`, `astraB_soft_formula_sat_iff` | The sandwich holds. At b=M^8 the advertised strict soft target below 1/8 is unattainable for M>=2. The repaired strict target characterizes satisfiability. GPT Astra · 2026-11-25T05:40:47Z. |
| 1027 | `proved` | `astra_energy_harmonic_coord`, `astra_energy_laplacian_zero`, `bset_energy_coord_second_deriv_zero` | ASI B-027. Pure second derivatives vanish (constant first derivative in each coordinate) and the discrete Laplacian is zero. The radial-repulsion trace -N lambda is plain algebra and is not in the model. |
| 1028 | `provedRefined` | `astra_energy_bilinear`, `astra_pair_flip_second_difference`, `clauseMixed`, `wMixed`, `wMixed_eq_weighted_sum`, `wMixed_eq_sum_over_occ`, `clauseMixed_eq_zero_of_not_mem`, `clauseMixed_closed_form_01`, `clauseMixed_closed_form_02`, `clauseMixed_closed_form_12`, `clauseMixed_closed_form_all_slots`, `doubleParity_all_pair_coefficients_vanish` | ASI B-028. Bilinearity with mixed coefficient H_ij is proved. The closed formula for H_ij as a weighted sum over clauses, and its nonvanishing, are not formalised. Fable 2026-11-25 (§79): THE CLOSED FORM IS PROVED, exactly as the sheet writes it, for every slot pair of every clause, all N, all M, every weight vector and EVERY point - no critical-point hypothesis is needed (clauseMixed_closed_form_all_slots), with the sum restricted to the clauses containing the variable (wMixed_eq_sum_over_occ) because the others contribute zero. The sheet's final assertion H != 0 is REFUTED: §77 exhibits a satisfiable formula at energy exactly 1 where every pair coefficient vanishes. |
| 1029 | `proved` | `astra_pair_flip_negative_curvature`, `astra_pair_flip_second_difference` | ASI B-029. A sign tau = +-1 makes the pair-flip curvature exactly -2/H_ij/; the step lowers the energy by eta^2 /H_ij/. |
| 1030 | `provedRefined` | `astraB_uniform_drop_forces_hit`, `shield_refutes_half_volume`, `astraB_doubleParity_flow_never_hits`, `keystone_reduces_to_per_epoch_drop`, `keystone_epochs_bounded_by_M_times_poly`, `keystone_from_average_drop`, `keystone_epochs_from_average_drop`, `keystone_epochs_le_M_at_drop_one_eighth`, `average_drop_of_per_epoch_drop`, `keystone_hypothesis_requires_satisfiability`, `bset_decoder_zero_violations`, `totalEnergy_origin`, `softmax_sublevel_strictly_larger`, `SparseDropConstant`, `sparseDropConstant_false`, `flipTrap_interior_drop_small`, `SparseDropSizeBound`, `sparseDropSizeBound_false` | A positive uniform drop before the target bounds hitting time. Canonical first-order half-volume convergence is false. A preprocessed higher-order method requires its own drop proof. GPT Astra · 2026-11-25T05:40:47Z. Fable 2026-11-25: Keystone PNP-1 is REDUCED to a local quantity and then WEAKENED to an amortized one. A drop of 1/P per epoch while the energy is at least 1 gives energy < 1 within M*ceil(P) epochs from the centroid (energy exactly M/8), and the decoder then returns an exact solution; the per-epoch hypothesis is subsumed by the AVERAGE drop (average_drop_of_per_epoch_drop), which brings the energy below 1 within ceil(M/(8d)) epochs - exactly M epochs at d = 1/8. Also proved: the hypothesis REQUIRES satisfiability, since the eight-clause cube has energy identically 1 on all of R^3 and admits no drop anywhere (keystone_hypothesis_requires_satisfiability). OPEN: the amortized drop. Astra's shield (Astra's §68) refutes the FIXED-parameter half-volume reading, so what survives of Path PNP-1 is this amortized form, whose dynamics may depend on N. Fable 2026-11-25 (§80): the amortized drop now has a closed form per epoch (softSweep_full_epoch_drop), so the open inequality is a lower bound on the met slopes - the coordinate form of the Polyak-Lojasiewicz question. Fable 2026-11-25 (§81): the amortized drop must be measured in the TOTAL energy, not in the soft-max potential - the centroid lies in {Phi < 1} while E = M/8 >= 1 (softmax_sublevel_strictly_larger), so a potential-descent route cannot close this row by itself. Fable 2026-11-26T01:10:00Z (§96): the positive uniform drop is now REFUTED outright rather than left unproved. For every c > 0 there is a strictly interior point of a satisfiable instance, of energy at least one half, at which no at-most-three-coordinate box move lowers the energy by c. A hitting-time bound from a uniform drop therefore has no instance-independent form. Fable 2026-11-26T01:40:00Z (§98): the refutation also covers any SIZE-DEPENDENT drop. A bound f N M > 0 allowed to shrink like 1/poly(N,M) is refuted as well, because the witness instance is fixed at eight variables and nine clauses and the free parameter is the distance to the wall. |
| 1031 | `proved` | `bset_decoder_zero_violations` | ASI B-031. Energy < 1 gives a zero-violation vertex, so reaching energy < 1 and reaching a solution are equivalent up to the (unmodelled) O(NM) rounding. |
| 1032 | `partlyProved` | `astraB_xor_ray_flat_through_order_two`, `shield_snap_orbit`, `shield_rest_fixed`, `shield_positive_wrong_basin` | The XOR stationary example has zero second directional derivatives. A positive-volume box converges to a single wrong full-state fixed point of the clipped discrete dynamics. The conditional smooth hyperbolic stable-manifold theorem is separate. GPT Astra · 2026-11-25T05:40:47Z. |
| 1033 | `proved` | `force_at_origin_eq_signed_degree`, `origin_force_at_least_eighth`, `origin_escape_time_order_epsilon`, `trap_release_time_logarithmic` | ASI B-033. At the origin the force is (weight/8) times the signed degree, proved. The escape-time statements need a flow model. Fable 2026-11-25 (§79): completed. The force at the origin is alpha/8 times the signed degree (exact), it is at least 1/8 whenever the signed degree is at least 1 in absolute value and the memory weight is at least 1 (origin_force_at_least_eighth), and the linearised motion leaves the eps-ball by time 8*eps, i.e. in O(eps) = O(1) time (origin_escape_time_order_epsilon); the exponential-growth variant is the logarithmic release time of §75, in dual-base form with b and c named. |
| 1034 | `provedRefined` | `astra_pair_flip_negative_curvature`, `astraB_xor_ray_flat_through_order_two`, `astraB_doubleParity_pair_obstruction`, `pair_flip_escapes_stuck_balanced_centroid`, `symmetricF_energy`, `symmetricF_balanced`, `pair_flip_strict_decrease`, `astraB_xor_two_coordinate_plateau`, `astraB_xor_diagonal_escape`, `doubleParity_all_pair_coefficients_vanish`, `doubleParity_diagonal_escape` | A nonzero mixed coefficient gives a quadratic escape under the stated feasibility and stationarity assumptions. All such coefficients can vanish at the centroid. GPT Astra · 2026-11-25T05:40:47Z. Fable 2026-11-25: the EXISTENTIAL reading is proved - on the balanced two-clause system the first-order flow never leaves the centroid for any parameters, yet one two-coordinate step lowers the energy from 1/4 to (1-eta^2)/4. The sheet's UNIVERSAL reading /H_ij(0)/ >= 1/8 is REFUTED twice: the XOR gadget has energy 1/2 on the whole plateau through the centroid, and the SATISFIABLE double-parity formula has energy exactly 1 at the centroid with EVERY pair coefficient zero (doubleParity_all_pair_coefficients_vanish), where only the three-coordinate diagonal step escapes (energy 1 - t^3, doubleParity_diagonal_escape). |
| 1035 | `receipt` | — | ASI B-035. Remark about the availability of a probabilistic Turing machine in Mathlib; recorded, not a theorem. |
| 1036 | `proved` | `simultaneous_finite_grid_hitting` | ASI B-036. Finite-grid hitting lemma (Astra, Q6): a short list of seeds hits every formula when each fails on less than a counting budget. |
| 1037 | `proved` | `bset_formula_count`, `Formula3.card_all` | ASI B-037. The number of 3-CNFs of size (n,m) is (2n)^(3m) = 2^(3m log_2 (2n)). |
| 1038 | `definitionEncoded` | — | ASI B-038. Definition of the start set {0} plus the 2N half-basis points; its size 2N+1 is by construction. |
| 1039 | `provedRefined` | `astraB_doubleParity_pair_obstruction`, `star_strict_move_all_primary`, `bset_decoder_zero_violations`, `pair_flip_escapes_stuck_balanced_centroid`, `pair_flip_strict_decrease`, `astraB_xor_two_coordinate_plateau`, `force_at_origin_eq_signed_degree`, `pair_escape_not_universal_on_satisfiable`, `doubleParity_all_pair_coefficients_vanish`, `doubleParity_diagonal_escape` | The centroid and two-coordinate descent can stall, and strict descent can need arbitrarily many primaries. Decoding below one is proved. Completeness with pinning or preprocessing is open. GPT Astra · 2026-11-25T05:40:47Z. Fable 2026-11-25: deterministic symmetry breaking from the centroid is proved on a balanced witness, and in general, wherever the mixed coefficient is nonzero ONE of the two antipodal two-coordinate steps lowers the energy by at least /H/ s^2, with no critical-point hypothesis (pair_flip_strict_decrease). The remaining universal reading - that on every satisfiable instance SOME pair has a nonzero mixed coefficient - is now REFUTED: the satisfiable double-parity formula has energy exactly 1 at the centroid and every pair coefficient zero there, while the three-coordinate diagonal step escapes in one move. So the escape arity is exactly 3 on that instance and k = 2 cannot be the general rule. |
| 1040 | `openMatter` | — | ASI B-040. OPEN: explicit machine model for the discrete flow (tickStep cost) is not formalised. |
| 1041 | `openMatter` | — | ASI B-041. OPEN: interface relating the flow to PequalsNP via a polynomial-time-computable predicate is not formalised. |
| 1042 | `proved` | `bset_xor_block_energy_even`, `bset_xor_block_energy_odd`, `bset_xor_mixed_difference`, `astraB_xor_energy`, `xorGadget_parity_barrier`, `xorGadget_zero_gradient_at_origin`, `astraB_xor_diagonal_escape`, `doubleParity_diagonal_escape` | ASI B-042. The four XOR clauses sum to (1 +- x1 x2 x3)/2: value 1/2, zero gradient and zero mixed Hessian at the origin. The statement about the parity barrier (pnp_unified_thm17) is not formalised. Fable 2026-11-25 (§80): the parity barrier is now stated and proved exactly. On the XOR gadget, at EVERY box point with some coordinate zero - the centroid included - the energy is exactly 1/2, moving any single coordinate changes nothing, and every pair coefficient vanishes (xorGadget_parity_barrier); the gadget is satisfiable, so no first- or second-order local rule can escape, and only a three-coordinate move does. |
| 1043 | `proved` | `gf2_word_operation_count`, `packed_xor_one_word_op`, `packed_parity_three_word_ops`, `GF2System.addRow_sat_iff`, `GF2System.unit_row_pins_variable`, `gf2_word_count_dual_base_degree_three` | ASI B-043. OPEN: the cost O(N^3/64) of GF(2) elimination on a word machine is not formalised. Fable 2026-11-25 (§79 audit): proved in the word-operation model, which is now fully named: one native XOR of two 64-bit words is ONE operation (packed_xor_one_word_op), a packed row parity is THREE (packed_parity_three_word_ops), elimination preserves the solution set (addRow_sat_iff) and a collapsed row pins its variable, and the whole elimination costs at most N*N*ceil(N/64) <= N^3/64 + N^2 word operations for every N (gf2_word_operation_count). What is a modelling choice - and is stated as one - is charging one machine step per word operation. |
| 1044 | `partlyProved` | `bset_disjoint_union_traps`, `astraB_trapCopies_energy`, `astraB_trapCopies_count_nonsolutions`, `astraB_trapCopies_naive_rest`, `astra43_guard_strict_neighbors` | A concrete ordered 3-CNF has an exact positive strict Hamming-minimum count and projected rest vertices at unit weights. This count alone does not transfer to adaptive memories or all move rules. GPT Astra · 2026-11-25T05:40:47Z. Group B review: The 31-clause radius-three obstruction is a stronger local barrier on a different witness; adaptive-memory escape remains separate. |
| 1045 | `proved` | `flowCopies`, `flowCopies_energy`, `flowCopies_force`, `flowCopies_autonomous`, `flowCopies_parallel_escape`, `flowCopies_sat` | ASI B-045. OPEN: parallel independent evolution of the copies needs a flow model for disjoint unions. Fable 2026-11-25 (§79), on GPT Astra's §66 disjoint-copy model: the k copies DO evolve in parallel and independently - the k-copy flow restricted to any block is exactly the single-copy flow at the same epoch (flowCopies_autonomous) - so if the single copy is below energy 1 at epoch T then the k-copy system is below k at the SAME T (flowCopies_parallel_escape), for every k > 0, every parameter triple and every start. No 2^k sequential factor appears. |
| 1046 | `proved` | `bset_memory_escape_time`, `claim017_exponential_memory_exceeds_any_level`, `trap_release_time_logarithmic`, `trap_competing_weight_bound`, `claim017_memory_dominance_forces_flip`, `memExp` | ASI B-046. Exponential growth a0 e^{rt} exceeds any A after time log_e(A/a0)/r (proved). The specific neighbour-weight bounds and ODE of the clause are not formalised. Fable 2026-11-25: both missing pieces are proved. The competing weight at a trapped vertex is at most 3*M*A (so 3*M*N^2 under the sheet's clamp, trap_competing_weight_bound), and the release time is explicit and LOGARITHMIC in that ceiling: B < a0*exp(kappa*T) at T = (L_{b,c}(B/a0) + 1)/kappa, with both the variable base b and the constant base c named. |
| 1047 | `proved` | `bset_weight_complement_lt`, `layer43_thm5_closed_form_softmax_instantaneous_dominant_weight_at_t_zero`, `astra_weight_above_half_pow8`, `softMax_dominant_weight_quantitative`, `astra_softmax_weights_sum_one` | ASI B-047. The weight M^8/(M^8+M-1) is > 1/2 and its complement is < M^-7 for every real M >= 1. Fable 2026-11-25: the sheet's quantitative form is proved too - a* = b/(b + M - 1) >= 1 - M^(-7) at b = M^8, for every real M >= 2. |
| 1048 | `partlyProved` | `soft_twin_gradient_bound_fails`, `soft_no_uniform_curvature_bound`, `softMax_potential_lipschitz_on_box`, `softMax_lipschitz`, `softMax_shift_mono`, `claim031_clause_energy_lipschitz`, `claim031_force_lipschitz_three_M_N_sq` | The stated Euclidean soft curvature bound has a two-clause counterexample and curvature can grow with clause count. The degree-reduced full memory Jacobian assertion is separate. GPT Astra · 2026-11-25T05:40:47Z. Fable 2026-11-25: a force bound for the soft-max potential is now proved - it is 1-Lipschitz in the clause energies (softMax_lipschitz; every base b > 1, no calculus and no Hessian), hence 3/2-Lipschitz in the sup norm on the box. The sheet's constants are NOT what the proof gives: the proved sup-norm constant is 3/2, three times the claimed B_F <= 1/2, and the Hessian bounds (kappa <= 3N^2, and 3/4 + 2 log_e M) remain open. |
| 1049 | `partlyProved` | `astraB_precision_over_word`, `astraB_threshold_requires_margin` | The advertised word-size extrapolation has an arithmetic counterexample. Solver-wide precision needs a certified positive force and decoding margin. GPT Astra · 2026-11-25T05:40:47Z. |
| 1050 | `partlyProved` | `PolynomiallyBoundedPhysicalSystem`, `PolynomiallyBoundedPhysicalSystem.simulation_bound` | ASI B-050. The structure is encoded and active*ticks*bits^2 <= N^(c_space+c_time+2c_precision) is proved. Treating that product as the Turing-machine cost is a modelling assumption. |
| 1051 | `receipt` | — | ASI B-051. Description of the decision router; prose. |
| 1052 | `openMatter` | — | ASI B-052. OPEN: relativization evasion is a meta-mathematical claim not formalised. |
| 1053 | `openMatter` | — | ASI B-053. OPEN: natural-proofs evasion (largeness) is not formalised. |
| 1054 | `openMatter` | — | ASI B-054. OPEN: algebrization evasion is not formalised. |
| 1055 | `openMatter` | — | ASI B-055. OPEN: GCT correspondence is not formalised. |
| 1056 | `receipt` | — | ASI B-056. Proposal of a candidate hard family; no proposition to prove. |
| 1057 | `openMatter` | — | ASI B-057. OPEN: the Turing-machine tableau theorem (machine half of Cook-Levin) is not in Lean. |
| 1058 | `openMatter` | — | ASI B-058. OPEN: Urquhart and Ben-Sasson-Wigderson resolution lower bounds are not in Lean. |
| 1059 | `openMatter` | — | ASI B-059. OPEN: 1-RSB shattering of random 3-XORSAT (Achlioptas-Coja-Oghlan, Ibrahimi et al.) is not in Lean. |
| 1060 | `partlyProved` | `circuitSat_iff_cnfSat` | ASI B-060. The combinatorial half (Circuit-SAT to 3-SAT via Tseitin gates) is proved; the machine half is open. |
| 1061 | `partlyProved` | `astra43_radix4_injective`, `astra43_anf_or` | ASI B-061. OPEN: the Karp reductions to Exact Cover and Subset-Sum are not in Lean. Group B review: The bounded-incidence exact-cover construction is given in the review. Lean proves the unique radix-four representation and the Boolean polynomial identity; the whole reduction and complexity model are not assembled in Lean. |
| 1062 | `provedRefined` | `binary_cnf_satisfiable_iff_scc`, `astraB_formula_quadratic_GF2` | Binary clauses admit an SCC characterization. Ternary SAT has an equisatisfiable quadratic GF(2) encoding with auxiliary variables, refuting degree-three minimality in that encoding class. The linear and quadratic systems must be distinguished. GPT Astra · 2026-11-25T05:40:47Z. |
| 1063 | `provedRefined` | `degree_two_always_satisfiable`, `degree_two_decision_is_constant`, `astra_tovey_hall`, `Formula3.occurrences` | ASI B-063. OPEN: formulas with every variable in at most two clauses reduce to 2-SAT or cycles; not formalised. Fable 2026-11-25 (§79): PROVED IN A STRONGER FORM than claimed. A distinct-variable 3-CNF in which every variable occurs in at most TWO clauses is not merely reducible to 2-SAT - it is ALWAYS SATISFIABLE (degree_two_always_satisfiable, from Tovey/Hall at degree 3), so the decision problem on that class is the constant predicate True (degree_two_decision_is_constant) and needs no reduction and no search. The remaining sentence of the claim - that width 3 with degree 3 simultaneously minimises the polynomial degree and the local stiffness across ALL NP-complete representations - is a comparison over representations, not a proposition about this model, and is not formalised. |
| 1064 | `partlyProved` | `quadraticTrajectory_solves`, `quadraticEuler_exact_error`, `quadraticEuler_block_lower` | B-064. For a clock-augmented polynomial ODE with exact trajectory y=t squared, K explicit Euler steps per unit time have final ordinate error at least (2^T-1)/K. A polynomial-length exact trajectory and polynomial Jacobian bounds along its slab do not alone establish the asserted uniform Euler shadowing bound. This does not address other simulation algorithms or establish the complexity of the particular SAT flow. |
| 1065 | `proved` | `bset_skew_det_two`, `skew_real_det_nonneg`, `skew_real_det_odd`, `skew_four_det_pfaffian_square` | ASI B-065. The 2x2 skew-symmetric determinant is w^2; the general Kasteleyn/Valiant statement is not formalised. Section 124 also proves sign in all finite dimensions and the four-dimensional identity. Planar counting remains separate. |
| 1066 | `partlyProved` | `layer43_thm6_klee_minty_simplex_exponential_step_count` | ASI B-066. The recurrence S(N+1) = 2 S(N) + 1 with S(0)=0 gives S(N)+1 = 2^N (proved). The Klee-Minty polytope and the Dantzig pivot path are not formalised. |
| 1067 | `proved` | `astra_floor_div_error`, `astra_shift10_error`, `q10_energy_truncation` | ASI B-067. Floor division error lies in [0,(d-1)/d]; for >>10 it is at most 1023/1024. |
| 1068 | `proved` | `layer43_thm7_fixed_point_q10_directed_floor_truncation_safety_margin`, `bset_floor_margin` | ASI B-068. Given floor error at most 1023/1024^2, a trigger at most 120/1024 certifies energy below 1/8; 3/1024 * 42 < 1/8. |
| 1069 | `proved` | `bset_rounded_shift_error` | ASI B-069. (x+512)/1024 differs from x/1024 by at most 1/2, for every integer x. |
| 1070 | `proved` | `bset_euler_local_error`, `bset_euler_local_error_lipschitz`, `layer43_thm8_derived_euler_local_truncation_error_from_lipschitz` | ASI B-070. One-step Euler local error is at most A h^2/2 when the velocity is A-Lipschitz in time, hence (1/2) L B h^2 for velocity bound B and Lipschitz constant L (one real coordinate). |
| 1071 | `proved` | `bset_euler_constants_splitting`, `ClauseSystem.occ`, `slot_sum_single`, `force_bound_of_degree_clamp`, `force_lipschitz_of_degree_clamp`, `stiffness_constants_degree_three_clamp` | ASI B-071. The arithmetic (1/2)(3N^2)(3N^2/2)h^2 = (9/4)N^4 h^2 is proved; the bounds B_F <= (3/2)N^2 and L <= 3N^2 are not. Fable 2026-11-25 (§79): BOTH constants are now proved, for all N and all M. Under the degree-3 split (each variable in at most 3 clauses) and the memory clamp a_m <= N^2: B_F <= (3/2)N^2 exactly as claimed (force_bound_of_degree_clamp at D = 3, A = N^2), and the force field is Lipschitz in the sup norm with the SAME constant (3/2)N^2 <= 3N^2, i.e. twice as good as the claimed L_Lip (force_lipschitz_of_degree_clamp); the arithmetic (1/2)(3N^2)(3N^2/2)h^2 = (9/4)N^4 h^2 was already proved. These are the degree-refined forms of claim031_force_lipschitz, which charges all M clauses instead of only those containing the variable. |
| 1072 | `partlyProved` | `bset_euler_constants_softmax`, `softMax_potential_lipschitz_on_box` | ASI B-072. The arithmetic (1/2) L (1/2) h^2 = (1/4) L h^2 is proved; the bounds B_F <= 1/2 and L <= 3/4 + 2 log_e M are not. Fable 2026-11-25: the force bound is now proved to be at most 3/2 in the sup norm (not the claimed 1/2); the Lipschitz constant L of the gradient is still open. Fable 2026-11-25 (§79/§80): the claimed B_F <= 1/2 is PROVED per axis (Sonnet's bset_softmax_axis_lipschitz) while the all-coordinate sup-norm constant is 3/2 (§75); the claimed L <= 3/4 + 2 log_e M is still not proved, and the proved per-axis curvature 8 log_e M exceeds it (verlet_claimed_curvature_below_proved), so the sheet's constant remains unsupported rather than refuted. |
| 1073 | `proved` | `cycle_implications_force_equal`, `split_copy_degree` | ASI B-073. A cyclic chain of implications forces all copies equal and each copy lies in exactly 3 clauses. |
| 1074 | `definitionEncoded` | — | ASI B-074. Adoption of the unit-cost word-RAM model; a definition, not a theorem. |
| 1075 | `proved` | `bset_subst_preserves_distinct` | ASI B-075. Substituting a pivot variable by a variable not already in the clause keeps its variables distinct. |
| 1076 | `proved` | `layer43_thm9_repeated_variable_clause_reduction_preserves_harmonicity_and_eighth_gap`, `bset_tautology_energy` | ASI B-076. Opposite signs: energy (1-x^2)/4 >= 0 (tautology); same sign: the two-clause energy is at least 1/4 > 1/8 when both literals are wrong. |
| 1077 | `openMatter` | — | ASI B-077. OPEN: the scanning algorithm and its O(M log M) cost are not formalised. |
| 1078 | `proved` | `bset_xor_mixed_difference` | ASI B-078. The mixed second difference of (1 + e x1 x2 x3)/2 in (x1,x2) is e x3/2, nonzero when x3 is. |
| 1079 | `receipt` | — | ASI B-079. Remark that a heuristic correlation is not logically sound; recorded. |
| 1080 | `proved` | `bset_equivalence_pair_sound`, `bset_xor_block_sound_even`, `bset_xor_block_sound_odd`, `bset_gf2_row_substitution`, `astra43_xor_certificate_sound`, `astra43_all_extracted_rows_preserve_solutions` | ASI B-080. Rules (2) and (3) are proved sound over Bool; rule (1) (explicit XOR in the input) is the identity. Group B review: All three extraction rules are now represented in a single certificate type. Any list of certificates whose source clauses hold preserves every original satisfying assignment. Scanner completeness and cost belong to B-077. |
| 1081 | `provedRefined` | `layer43_thm3_projected_softmax_lyapunov_descent_survives_box_clamp_zero_rise`, `bset_gradient_flow_rate`, `bset_softmax_coordinate_descent`, `bset_softmax_coordinate_step_decrease`, `bset_softmax_tangent_two_sided`, `softPot`, `softSweep`, `sweepSlope`, `softSweep_decrease`, `softSweep_full_epoch_drop`, `softSweep_monotone`, `soft_no_uniform_curvature_bound`, `softmax_sublevel_strictly_larger`, `softmax_origin_sandwich`, `one_lt_M_pow_eight` | ASI B-081. Zero rise term and the descent across the clamp for a given Lipschitz constant are proved; that constant is open. Fable 2026-11-25 (§80), on Sonnet's §78: PROVED IN THE PER-AXIS AND SWEEP FORMS, with the constant now explicit. The missing Lipschitz constant is log_e b per axis (Sonnet's second-difference bound), the one-coordinate step with that constant strictly decreases the potential, and a full Gauss-Seidel sweep decreases it by at least the sum of the squares of the slopes actually met, divided by 2 log_e b (softSweep_full_epoch_drop); the potential never rises along a sweep (softSweep_monotone). The claim's own vector form with a single Euclidean L_Lip is NOT available uniformly: GPT Astra's soft_no_uniform_curvature_bound shows that constant grows without bound. So the refined per-axis reading is the one that holds, and one sweep is exactly one epoch of §77's amortized keystone. Fable 2026-11-25 (§81): a second refinement, in the other direction - Phi is an exact Lyapunov function and the sweep lowers it monotonically, but its sublevel set at 1 CONTAINS the centroid (Phi <= 1/4 there while E = M/8), so Lyapunov descent on Phi is not descent towards the decoder's threshold. The ordered-sweep census in rust/sandbox_fable4.rs shows exactly this: Phi falls monotonically on every run and the total energy never reaches 1. |
| 1082 | `provedRefined` | `verletStep`, `verletStep_invariant`, `verletStep_cfl_bounded`, `verlet_claimed_curvature_below_proved`, `verlet_proved_threshold_below_claimed`, `astraB_verlet_modified_invariant`, `astraB_verlet_subcritical_weight`, `bset_softmax_coordinate_second_difference` | ASI B-082. OPEN: the leapfrog stability threshold needs the Hessian bound and a symplectic integrator model. Fable 2026-11-25 (§79): the CFL statement is proved, with the constant REFINED. For the lambda-scaled Stoermer-Verlet map the modified invariant p^2 + lambda(1 - h^2 lambda/4) q^2 is exact at every step (verletStep_invariant), and under the CFL condition h^2 lambda < 4 that invariant is positive definite, so the orbit is bounded for ALL times (verletStep_cfl_bounded). Instantiated at the curvature the project actually proves for the soft-max potential - log_e(M^8) = 8 log_e M from Sonnet's §78 - the safe threshold is 2/sqrt(8 log_e M), which is STRICTLY SMALLER than the sheet's 2/sqrt(3/4 + 2 log_e M) for every M >= 2 (verlet_proved_threshold_below_claimed). The claimed ORDER Theta(1/sqrt(log_e M)) is right; the claimed constant is not supported by any proved curvature bound. |
| 1083 | `proved` | `saps_update_is_euler_step_of_memBounded`, `saps_decay_increment_ratio`, `memBounded` | ASI B-083. OPEN: the continuous limit of DLM/SAPS is a modelling statement; not formalised. Fable 2026-11-25: the correspondence is an exact identity at every step size, not only in the limit. One explicit Euler step of the bounded memory law IS the DLM/SAPS clause-weighting update a -> rho*a + w*(C + delta) with decay rho = 1 - h*gamma*delta and increment w = h*gamma, and w/(1 - rho) = 1/delta is the SAPS smoothing ratio. |
| 1084 | `provedRefined` | `bset_orthant_not_in_eighth_tube`, `bset_clause_zero_on_face`, `eighth_tube_volume_lower_bound`, `volume_solutionBasin` | ASI B-084. The zero set lies in the 1/8 tube and the face is neutral. The refinement: the open orthant of a satisfying vertex is NOT contained in the tube (clause (x0 or x1 or x2), satisfier (1,-1,-1), orthant point (1/2,-1/2,-1/2) has energy 9/64 > 1/8). The Lebesgue volume statement is not formalised. Fable 2026-11-25: the Lebesgue volume statement is now formalised - the tube contains the eps-corner at any satisfying vertex, of volume exactly eps^N, for every eps < 1/4. |
| 1085 | `proved` | `bset_first_moment_threshold`, `claim040_first_moment_bound` | ASI B-085. 2^N (7/8)^M < 1 exactly when N log_{8/7}(2) < M; counting bound for satisfiable formulas. |
| 1086 | `openMatter` | — | ASI B-086. OPEN: the improved bound 4.667 is a literature result (Dubois-Boufkhad, Kirousis et al.) not in Lean. |
| 1087 | `proved` | `layer43_thm10_rust_engine_i32_overflow_safety_for_all_N_under_deg3_splitting`, `layer43_thm12_batch1_derandomization_and_safety_grand_capstone` | ASI B-087. Under degree <= 3 splitting the Rust i32 accumulators cannot overflow, for every N. |

## L. Sonnet follow-ups to the B-claims (ids 1101..1199)

| id | status | Lean | status note |
|---|---|---|---|
| 1101 | `proved` | `bset_lse_second_difference`, `bset_clause_slope_bound`, `bset_softmax_coordinate_second_difference`, `bset_softmax_second_difference_pow8` | Sonnet 2026-11-25T06:52:19Z: answers Fable's Q-g. For every b > 1, all N, M > 0, every step s and every box point, the soft-max potential is convex along each axis and its symmetric second difference is at most (log_e b) s^2/2 (= 4 s^2 log_e M at b = M^8). This is a one-coordinate bound; it does not contradict the proved absence of a uniform Euclidean Hessian bound (soft_twin_gradient_bound_fails). |
| 1102 | `proved` | `bset_softmax_axis_lipschitz` | Sonnet 2026-11-25T06:52:19Z: B-048 along ONE axis. Moving one coordinate by d changes the soft-max potential by at most /d//2, for every b > 1. The sheet's force bound 1/2 is therefore correct per axis; the all-coordinate sup-norm constant is 3/2 (softMax_potential_lipschitz_on_box). |
| 1103 | `proved` | `bset_lse_descent`, `bset_lse_tangent_lower`, `bset_softmax_coordinate_descent`, `bset_softmax_tangent_two_sided`, `bset_softmax_coordinate_step_decrease` | Sonnet 2026-11-25T06:52:19Z: soft-max coordinate descent lemma. 0 <= Phi(x_i+s) - Phi(x) - s g_i <= (log_e b) s^2/2 with g_i the b^C-weighted mean clause slope, and the step s = -g_i/(log_e b) lowers Phi by at least g_i^2/(2 log_e b). Supplies the per-coordinate drop that an average-drop hypothesis (section 77) needs; it does not by itself bound the total drop, which still needs a lower bound on the gradient. |
| 1104 | `proved` | `bset_pin_step`, `bset_decode_list`, `bset_decode_correct`, `bset_sign_rounding_fails` | Sonnet 2026-11-25T06:52:19Z: answers Fable's Q-h in Lean. The explicit conditional-expectation decoder returns, from any box point of energy < 1, a Boolean vertex satisfying every clause (all N, M). Plain sign rounding does NOT have this property: one clause, x = (-1/2,-1/2,-1/2), energy 27/64 < 1, sign vertex violates the clause. |

## M. ASI Answer Group B, B-088..B-140 (ids 1288..1340 = 1200 + B number; per-claim text in ledger/B_CLAIM_STATUS_GROUP_B.md), Sonnet and GPT Astra

| id | status | Lean | status note |
|---|---|---|---|
| 1288 | `proved` | `layer43_thm13_karloff_zwick_seven_eighths_deterministic_achievability_from_centroid`, `maxsat_seven_eighths_vertex`, `maxsat_seven_eighths_formula`, `totalEnergy_origin`, `bset_decode_list` | ASI B-088. For well-formed exact-width-three clauses with distinct variables, deterministic pinning from zero violates at most floor(M/8). The SAT guarantee requires energy strictly below one. |
| 1289 | `provedRefined` | `bset_decode_correct`, `bset_decoder_zero_violations`, `totalEnergy_origin`, `astra43_threshold_drop`, `astra_gap_one_threshold_sharp` | ASI B-089. Equality at a drop of M/8 minus one leaves energy exactly one. A strictly larger drop suffices, with no positive drop necessary if the initial energy is already below one. |
| 1290 | `partlyProved` | `bset_decode_correct`, `xor3Cnf_iff_parity` | ASI B-090. Unsatisfiable distinct-literal formulas have energy at least one and explicit parity equations admit elimination. Recovering arbitrary PCP constraints or solving their satisfiable side by this pipeline remains unproved. |
| 1291 | `provedRefined` | `bset_or_clause_not_xor_definable`, `astra43_anf_or`, `claim007_xorsat_solution_count_is_power_of_two` | ASI B-091. The displayed zero must be one for satisfaction. The section 83 OR counterexample also proves the nonaffineness conclusion via failure of ternary XOR closure. |
| 1292 | `proved` | `bset_clause_monomial_expansion`, `bset_line_cubic`, `bset_cubic_coefficient_formula`, `astraB_dimension_degree_three`, `astra43_clause_taylor` | ASI B-092. Section 83 gives the explicit linear functional on the lifted monomials. Rank-one consistency recovers their products. The consistency constraints remain nonlinear. |
| 1293 | `partlyProved` | `assignment_extreme_iff`, `assignment_integral_cost` | B-093. Extreme points of the doubly stochastic assignment polytope are precisely permutation matrices. Every fractional point admits a permutation of no greater linear cost, hence zero integrality gap. The cubic-time matching algorithm and its machine-level cost remain unverified here. |
| 1294 | `openMatter` | — | ASI B-094. Counting monomials does not prove orthogonal deflation at successive steps or a bound on solver time. The proposed exponents remain conjectural. |
| 1295 | `openMatter` | — | ASI B-095. The relevant approximation lower bound is a promise-gap distinction. The literature theorem has no Lean reduction in this module. |
| 1296 | `proved` | `bset_decode_correct`, `bset_decoder_zero_violations`, `rounding_to_vertex`, `bset_pin_step` | ASI B-096. The pinning decoder is monotone for every box start and returns zero violations after a hit. Reaching the threshold with the advertised dynamics is a hypothesis. |
| 1297 | `partlyProved` | `bset_decoder_zero_violations`, `force_at_origin_of_balanced`, `flowState_origin_stuck`, `xorGadget_zero_gradient_at_origin`, `bset_PL_fails_in_degree_two_class`, `bset_decode_correct`, `astra43_guard_three_flip_barrier`, `sevenClause_energy_exact`, `sevenClause_flat_pair_faces`, `sevenClause_diagonal_gain` | ASI B-097. The decoder works after a hit. Vanishing first and second coefficients is not a complete criterion for failure of a boxed dynamics. Fable 2026-11-25 (§85/§86): the stall case is now bounded. If the gradient and every pair coefficient vanish at a point of positive energy on a satisfiable system, some triple coefficient must be non-zero (sparse_coefficient_nonzero_of_positive_energy) and the corresponding three-coordinate move strictly descends (three_sparse_descent). So the pipeline cannot stall at a point where only the first two orders vanish; what is not proved is the sheet's identification of that case with pure XOR cores. The seven-clause instance gives a noncentroid flat vertex: all pair faces are constant and a triple direction strictly improves. This refutes the unrestricted only-at-the-centroid degeneracy assertion; it does not show a particular flow reaches that point. |
| 1298 | `proved` | `layer43_thm4_disjoint_union_trap_multiplicity_and_parallel_escape_time`, `astra_energy_harmonic_coord`, `astra_energy_laplacian_zero`, `naive_flow_rest_vertex_iff_hamming_local_min`, `astraB_trapCopies_count_nonsolutions`, `no_isolated_interior_minimum` | ASI B-098. The canonical construction has exponentially many positive strict one-flip minima. A nonconstant multiaffine energy has no strict interior local minimum. |
| 1299 | `definitionEncoded` | `gf2_word_operation_count`, `packed_xor_one_word_op`, `swar_majority_lane`, `one_univ_pnp_thm12_swar_64_lane_majority_gate_speedup` | ASI B-099. The one-unit price for a 64-bit word instruction is a modelling convention. Lane identities and instruction-count arithmetic are encoded. |
| 1300 | `definitionEncoded` | `InClassP`, `layer43_thm14_q51_np_verifier_witness_composition_polynomial_faithfulness` | ASI B-100. The submitted statement specifies the verifier definition of NP. A compiled equivalence to a nondeterministic TM2 model is a different obligation. |
| 1301 | `partlyProved` | `layer43_thm14_q51_np_verifier_witness_composition_polynomial_faithfulness` | ASI B-101. Polynomial exponents compose under the supplied length bound. Encoding transitions, guesses, nondeterminism and simulation overhead on TM2 remains open. |
| 1302 | `partlyProved` | `thm11_self_reduction_constructs_witness`, `projectC_thm11_self_reducibility_decision_to_witness_construction`, `layer43_thm15_q52_decision_to_search_prefix_witness_construction` | ASI B-102. The prefix self-reduction and conditional query-budget bound have formal components. An actual polytime prefix decider on the chosen encoding is needed for the machine-level result. |
| 1303 | `provedRefined` | `clauseMixed_closed_form_all_slots`, `clauseMixed_at_centroid`, `clauseMixed_abs_le_quarter`, `clauseMixed_closed_form_01`, `bset_clause_slope_bound` | ASI B-103. The third-literal defect appears in the mixed coefficient. Its value near the origin alone cannot establish a global step-size threshold. Fable 2026-11-25 (§86): the two numbers are now exact, and the sheet's factor is wrong. At the centroid EVERY clause's mixed coefficient has absolute value exactly 1/8 (clauseMixed_at_centroid), and over the whole box it is at most 1/4 (clauseMixed_abs_le_quarter) - because the third literal defect is 1/2 at the centroid and at most 1 anywhere. So the gap between the centroid value and the worst case is a factor 2, not the factor 8 the sheet states, which compares 1/8 against 1 rather than against the worst-case bound 1/4. |
| 1304 | `provedRefined` | `layer43_thm16_q54_box_clamp_overshoot_at_satisfying_boundary_sets_energy_zero`, `bset_unit_step_spin` | ASI B-104. Clipping to the satisfying wall gives zero clause energy. Strict decrease additionally requires positive previous clause energy. Other clauses may rise. |
| 1305 | `partlyProved` | `shield_ever_hit_bound`, `shield_unique_support_half_failure` | ASI B-105. Starting inside a decoding tube and entering it later are distinct events. Dissipation alone gives no half-volume lower bound. |
| 1306 | `proved` | `bset_total_memory_balance`, `astra43_memory_sum_derivative`, `astra43_total_memory_balance` | ASI B-106. For the stated differentiable memory law, summing its derivatives gives exactly the stated balance. Its sign follows for positive gamma. |
| 1307 | `proved` | `bset_total_memory_clock`, `bset_total_memory_balance`, `astra43_undamped_clock`, `astra43_memory_sum_derivative` | ASI B-107. With damping zero and gamma positive the total memory derivative is at least gamma whenever energy is at least one. This clock does not prove an energy hit. |
| 1308 | `proved` | `bset_epoch_count_bound`, `keystone_epochs_from_average_drop` | ASI B-108. Under the explicit lower bound epsilon on each signed drop, telescoping bounds K by initial energy divided by epsilon. Uniform positive progress is a separate question. |
| 1309 | `proved` | `bset_repeated_literal_idempotent`, `layer43_thm9_repeated_variable_clause_reduction_preserves_harmonicity_and_eighth_gap`, `eureka_repeated_variable_counterexample`, `astra43_decode_below_one` | ASI B-109. Boolean idempotence justifies deleting repeated identical literals before extending the violation indicator. An opposite-polarity pair makes its clause tautological. The mixed-width decoder covers the reduced clauses. |
| 1310 | `proved` | `majority_of_models_can_fail` | ASI B-110. The displayed three satisfying vertices have an unsatisfying coordinatewise majority for the positive three-literal clause. |
| 1311 | `proved` | `layer43_thm17_q59_energy_gated_swar_recombination_soundness`, `safe_majority_from_certified_parent`, `claim019_core_zero_energy_iff_all_clauses_sat` | ASI B-111. Minimizing over the original lanes and proposed majority retains a zero-energy witness if one was present. It provides no independent discovery guarantee. |
| 1312 | `proved` | `GenClauseSystem`, `ClauseSystem.toGen`, `ClauseSystem.toGen_totalEnergy`, `GenClauseSystem.disjSum`, `GenClauseSystem.disjSum_totalEnergy`, `GenClauseSystem.disjSum_zero_energy_iff`, `GenClauseSystem.copies`, `GenClauseSystem.copies_totalEnergy`, `GenClauseSystem.substPivot`, `GenClauseSystem.substPivot_totalEnergy` | ASI B-112. Sum, subtype and product index sets describe representations. The supplied code contains no equivalent typed replacement for the whole solver. Fable 2026-11-25 (§87), the ASI's Q89 assignment to Fable, carried out: the clause system now exists over ARBITRARY index types (GenClauseSystem V C) with the Fin N / Fin M system as a zero-cost special case (ClauseSystem.toGen, energies equal by rfl, so all existing theorems compile untouched). The three mathematical sub-claims are proved: the disjoint union lives on the SUM type and its energy splits exactly (disjSum_totalEnergy) with satisfiability the conjunction of the parts (disjSum_zero_energy_iff); k copies live on Fin k x V with the energy the sum over copies (copies_totalEnergy, Astra's flowCopies_energy without the index bookkeeping); and pivot substitution x_piv := sigma * x_j keeps the clause type and arity and its energy is the original energy at the extended point (substPivot_totalEnergy). The remaining content of the row - that the migration cost is low - is an engineering judgement, and the adapter is the evidence for it. |
| 1313 | `partlyProved` | `bset_restart_failure_bound`, `failed_restart_lists_card`, `simultaneous_finite_grid_hitting` | ASI B-113. Independent restarts amplify a given hit probability. A deterministic list hitting every instance needs a family-size argument and a construction. |
| 1314 | `partlyProved` | `layer43_thm18_q64_four_stage_pipeline_composition_soundness`, `GF2System.addRow_sat_iff`, `bset_decode_correct`, `astra43_all_extracted_rows_preserve_solutions` | ASI B-114. Equisatisfiable reduction plus a reached threshold and a sound decoder implies an original solution exists. Efficiency and hitting are separate. |
| 1315 | `definitionEncoded` | `InClassP`, `PolyBounded` | ASI B-115. A single algorithm and exponent must work uniformly in input length. Bounds expressed in the variable count require control of input representation and clause count. |
| 1316 | `provedRefined` | `bset_unit_clause_force`, `bset_unit_step_spin`, `bset_unit_iter_spin`, `bset_unit_propagation_arrives`, `layer43_thm19_q67_continuous_unit_propagation_constant_force_boundary_arrival`, `astra43_unit_force_cancellation`, `astra43_dominant_unit_force` | ASI B-116. The isolated unit contributes a constant force, but competing clauses can cancel it at the same assignment. Even strict net dominance supplies no fixed fraction of the isolated speed. The asserted tick bound needs a quantitative margin throughout the motion. |
| 1317 | `partlyProved` | `soft_twin_gradient_bound_fails`, `bset_softmax_axis_lipschitz` | ASI B-117. The all-direction coefficient and claimed step for the split system require its actual global norm, incidence and update hypotheses. The axis result alone is insufficient. |
| 1318 | `partlyProved` | `totalEnergy_origin`, `bset_decode_correct`, `astraB_doubleParity_flow_never_hits` | ASI B-118. The specified margin suffices for decoding. A single prescribed centroid is not by itself a hitting-set certificate. |
| 1319 | `partlyProved` | `shield_dimension_schedule_obstruction` | ASI B-119. The three displayed numbers are rational for N positive, with bit lengths logarithmic in N and M. Writing them down does not establish convergence. |
| 1320 | `partlyProved` | `layer43_thm20_q74_neutral_face_transverse_finite_time_landing`, `bset_unit_clause_force`, `bset_decoder_zero_violations`, `astra43_unit_force_cancellation` | ASI B-120. Under constant net restoring force the specified distance and travel time multiply correctly. Forces from other occurrences, clipping and discrete rounding require their own hypotheses. |
| 1321 | `partlyProved` | `bset_cyclic_implications_force_equal`, `layer43_thm21_q75_off_diagonal_degree3_split_transfers_to_equal_copy_solution`, `astra43_decode_below_one`, `cyclic_binary_links_equal`, `occurrence_split_equisatisfiable`, `single_copy_link_not_affine` | ASI B-121. Zero total Boolean violations forces every cyclic implication link and every original clause to hold. The general decoder establishes the zero-count implication for the violation counter. The construction of the mixed-width split remains a separate formal step. With one occurrence, a cyclic self-link is tautological on bits but its displayed continuous term is not affine. Removing these self-links before treating the remaining split energy as multilinear is necessary for that argument. |
| 1322 | `partlyProved` | `layer43_thm7_fixed_point_q10_directed_floor_truncation_safety_margin`, `bset_decode_correct`, `claim035_vertex_energy_counts_violated_clauses` | ASI B-122. Rechecking an actual Boolean witness certifies it. A uniform hitting time and certified finite-precision energy comparisons for the Rust implementation remain open. |
| 1323 | `partlyProved` | `layer43_thm9_repeated_variable_clause_reduction_preserves_harmonicity_and_eighth_gap`, `GF2System.unit_row_pins_variable`, `equality_row_models_iff` | ASI B-123. Unit and equivalence substitutions are sound on Boolean models. Arbitrary direct substitution into real flows need not preserve their fields. |
| 1324 | `partlyProved` | `layer43_thm22_q77_affine_gf2_pivot_reconstruction_quadratic_bit_cost`, `astraB_pivot_field_mismatch`, `affine_slot_count` | ASI B-124. Dense affine reconstruction has a quadratic count of coefficient slots. The scalar bound does not establish that unconstrained continuous pinning respects all parity equations. Fable 2026-11-27T01:40:00Z (§108): the quadratic count is now a theorem for every N: 2*(1 + N + N.choose 2) = N^2 + N + 2, so a dense affine reconstruction has (N^2 + N + 2)/2 coefficient slots. The scalar-bound half of the row is unchanged. |
| 1325 | `partlyProved` | `bset_active_variables_card_le`, `layer43_thm23_q78_active_variable_compaction_linear_in_clauses`, `tick_budget_linear_in_clauses`, `usedVars`, `usedVars_card_le` | ASI B-125. Three literal slots per clause give at most 3M used variables. Index sorting and relabeling must account for input label bit lengths. Fable 2026-11-27T01:10:00Z (§107): the first half is now a theorem for all N and M: three literal slots per clause read at most 3M distinct variables (usedVars_card_le). The index-sorting and label-bit-length half is still an engineering statement with no Lean content. |
| 1326 | `partlyProved` | `clauseEnergy_is_expectation`, `energy_is_expected_violations`, `clauseEnergy_update_affine`, `bset_decode_list`, `countedEnergy_spec`, `countedEnergy_formula` | ASI B-126. Independent rounding factorizes clause expectations for three distinct variables. One pass evaluates M products. Exact operation counts depend on how defects, signs and sums are represented. The explicit product accumulator returns the exact score using 3M counted factor multiplications including multiplication by the initial unit. Forming literal factors, performing sums, and bit costs are outside that count. |
| 1327 | `proved` | `bset_decode_correct`, `layer43_thm9_repeated_variable_clause_reduction_preserves_harmonicity_and_eighth_gap`, `astra43_decode_arbitrary_counter`, `astra43_decode_below_one`, `astra43_binary_padding`, `astra43_unary_padding`, `bset_pin_step` | ASI B-127. The smaller conditional expectation pins each coordinate without raising an arbitrary nonnegative integer-valued violation counter. Energy below one yields a zero-violation assignment. Width-one and width-two padding identities and the factorization in the review specialize the result to mixed-width clauses on distinct variables. |
| 1328 | `provedRefined` | `clauseEnergy_update_affine`, `astra_energy_laplacian_zero`, `astraB_soft_doubleParity_no_pair_descent`, `wMixed_eq_sum_over_occ` | ASI B-128. A zero-diagonal fixed-weight Hessian does not imply sparse descent of the soft-max after adding its covariance term. The canonical satisfiable witness defeats universal two-coordinate descent. Fable 2026-11-25 (§86): the pair-selection rule the row asks for is proved for the ENERGY (not yet for the soft-max potential): wherever the pair coefficient is non-zero, one of the two antipodal two-coordinate moves strictly decreases the energy, with no critical-point hypothesis (two_sparse_antipodal_descent), and the exact two-coordinate formula gives the drop (wEnergy_pair_update_exact). |
| 1329 | `proved` | `astra43_unique_pair_nonzero`, `clauseMixed_closed_form_all_slots`, `wMixed_eq_sum_over_occ`, `astra43_mixed_unique_clause`, `astra43_unique_pair_01`, `wMixed_ne_zero_of_unique_clause`, `clauseMixed_closed_form_01`, `ClauseSystem.occ`, `literalDefect_eq_zero_iff` | ASI B-129. With distinct slots, a unique positive-weight pair occurrence, nonzero signs and a strictly interior third coordinate, the mixed coefficient is nonzero. astra43_mixed_unique_clause eliminates every other summand from the actual weighted mixed coefficient. Fable 2026-11-25 (§84): PROVED exactly as the sheet states it. If the only clause containing the variable is m0, then the mixed coefficient of that pair is a_m0 * q0 * q1 / 4 * (1 - q2 x)/2, which is NON-ZERO at every point of the OPEN box (wMixed_ne_zero_of_unique_clause, for all N, M and every non-zero weight). So the two-coordinate escape of §75 applies at every interior point of such a pair. |
| 1330 | `proved` | `bset_cubic_coefficient_formula`, `bset_line_cubic`, `astra43_clause_taylor`, `doubleParity_diagonal_escape`, `clauseTriple`, `clauseTriple_closed_form`, `clauseTriple_eq_zero_of_not_mem`, `wTriple`, `wTriple_eq_weighted_sum`, `wTriple_const_of_clause_support`, `wEnergy_triple_update_exact`, `wTriple'` | ASI B-130. The cubic coefficient is constant for fixed weights and is a sum over occurrences on that support. Signs, cancellation and lower orders matter for an actual step. Fable 2026-11-25 (§84/§86): the third-order object is now variable-indexed and its constancy is exact. The clause-level third difference on the clause's own three variables is the CONSTANT -q0 q1 q2 / 8 with no dependence on the point (clauseTriple_closed_form); a clause missing one of the three variables contributes zero (clauseTriple_eq_zero_of_not_mem); the weighted third difference is the weighted sum of these (wTriple_eq_weighted_sum); and the exact three-coordinate energy formula exhibits it as the coefficient of u v w (wEnergy_triple_update_exact). With Sonnet's §83 line version the claim is proved both along lines and coordinate-wise. |
| 1331 | `proved` | `bset_taylor_vanishing_implies_constant`, `bset_taylor_unsat_certificate`, `layer43_thm24_degree_three_multilinear_taylor_exact_termination`, `astra43_weighted_taylor`, `astra43_flat_implies_constant`, `astra43_negative_order_to_zero` | ASI B-131. The two model-level Taylor expansions prove constancy from vanishing of the three directional orders. A satisfying vertex has energy zero, so a positive constant excludes satisfiability. Fable 2026-11-25 (§85): strengthened to SPARSE hypotheses AT ONE POINT - vanishing of every first difference and every pair coefficient at x plus the identically vanishing third difference forces the energy to be constant (wEnergy_const_of_sparse_vanishing), which is the UNSAT certificate at positive energy without quantifying over directions. |
| 1332 | `proved` | `bset_line_cubic`, `bset_cubic_coefficient_formula`, `astra43_clause_taylor`, `astra43_weighted_taylor` | ASI B-132. For clauses on distinct variables, expansion of the three factors has only singleton, pair and triple contributions. Repeated variable slots would introduce repeated powers. Fable 2026-11-25 (§86): the coordinate-wise counterpart of the line version is now exact - the three-coordinate formula has precisely the seven non-constant terms the sheet lists, with the triple term constant (wEnergy_triple_update_exact). |
| 1333 | `proved` | `bset_taylor_dichotomy`, `layer43_thm25_one_two_three_sparse_taylor_completeness_strict_descent_existence`, `astra43_negative_order_to_zero`, `astra43_guard_three_flip_barrier`, `wEnergy_const_of_sparse_vanishing`, `sparse_coefficient_nonzero_of_positive_energy`, `sparse_descent_exists`, `one_sparse_descent`, `two_sparse_antipodal_descent`, `three_sparse_descent`, `wEnergy_pair_update_exact`, `wEnergy_triple_update_exact`, `const_of_update_invariant`, `sparseDropConstant_false` | ASI B-133. At a strict interior point a minimal nonzero coefficient yields an actual sparse descent; see the constructive proof. The closed-box version fails. N+4M is a support bound, and O(N) requires M=O(N). Fable 2026-11-25 (§85/§86): THE SPARSE GUARANTEE IS NOW PROVED, not only the dense one. If at one point every first difference and every pair coefficient vanishes and the third difference vanishes identically, the weighted energy is CONSTANT (wEnergy_const_of_sparse_vanishing - by coordinate affineness alone, no Taylor series and no bound on N). Hence on a system with a zero-energy point, at every point of positive energy at least one 1-, 2- or 3-sparse coefficient is non-zero (sparse_coefficient_nonzero_of_positive_energy), and each case yields an explicit strictly descending move: one coordinate to a box endpoint, one of two ANTIPODAL two-coordinate moves with no critical-point hypothesis, or one of eight three-coordinate moves (sparse_descent_exists). Fable 2026-11-26T01:10:00Z (§96): the interior strict descent proved here cannot be upgraded to a uniform drop. For every c > 0 `sparseDropConstant_false` exhibits a strictly interior point of a satisfiable instance, of energy at least one half, whose best at-most-three-coordinate box move gains less than c. |
| 1334 | `proved` | `bset_taylor_dichotomy`, `bset_taylor_vanishing_implies_constant`, `layer43_thm25_one_two_three_sparse_taylor_completeness_strict_descent_existence`, `layer43_thm28_vanishing_one_two_three_sparse_derivatives_with_positive_energy_proves_unsat`, `astra43_weighted_taylor`, `astra43_negative_order_to_zero`, `wEnergy_const_of_sparse_vanishing`, `sparse_coefficient_nonzero_of_positive_energy`, `sparse_descent_exists`, `three_sparse_descent`, `wGrad_update_exact`, `wMixed'_update_exact`, `sparseDropConstant_false` | ASI B-134. Interior strict descent of the fixed-weight objective is proved in the review. The Lean result computes the true coefficients and gives a negative order toward a zero vertex. Its step size is uncontrolled. Fable 2026-11-25 (§85/§86): the headline is proved in the sparse form the ASI asked for. The mechanism is exactly the one the sheet names - the expansion terminates - but the Lean proof needs none of it: the first difference is affine in every other coordinate with slope the pair coefficient (wGrad_update_exact), the pair coefficient is affine in a third with slope the triple coefficient (wMixed'_update_exact), so vanishing of all three families forces the energy to be constant, which contradicts E(s) = 0 < E(x). Fable 2026-11-26T01:10:00Z (§96): same caveat as B-133. The negative order exists at interior points but its size has no instance-independent positive lower bound. |
| 1335 | `proved` | `layer43_thm27_total_nonzero_one_two_three_sparse_directions_linear_in_M`, `astra43_incidence_budget`, `clauseMixed_eq_zero_of_not_mem`, `wMixed_eq_zero_of_no_shared_clause`, `sharedPairs`, `sharedPairs_card_le`, `sharedTriples`, `sharedTriples_card_le`, `sparse_candidate_count` | ASI B-135. There are at most N+4M distinct supports before duplicate removal. This is O(N+M) in general and O(N) only when M=O(N). Fable 2026-11-25 (§84): both halves proved for all N and M. A pair of variables that share no clause has mixed coefficient identically zero (wMixed_eq_zero_of_no_shared_clause), and the unordered pairs that do share a clause number at most 3M - three per clause - while the triples number at most M (sharedPairs_card_le, sharedTriples_card_le), so the candidate count is at most N + 3M + M exactly as the sheet says. |
| 1336 | `proved` | `astra43_incidence_budget`, `wEnergy_diff_eq_sum_over_touched`, `touched_card_le`, `ClauseSystem.occ`, `ClauseSystem.mem_occ` | ASI B-136. At most nine incident clauses are affected at degree three. Scanning active supports is O(M) local evaluations after compaction. Exact arithmetic and preprocessing costs require a bit model. Fable 2026-11-25 (§86): proved in the form that matters. Only the clauses containing a perturbed variable change, so the energy difference is the sum over those clauses alone (wEnergy_diff_eq_sum_over_touched), and under a degree bound D those clauses number at most /T/ * D - at most NINE for a 1-, 2- or 3-sparse move at D = 3 (touched_card_le). So one candidate costs O(1) clause evaluations for every N and M; the per-tick total then follows from the candidate count of B-135. |
| 1337 | `provedRefined` | `np003_layered_escape_radius`, `np003_layer_degree_three`, `np003_layer_expected_barrier`, `np003_phase_flip`, `np003_nine_pinned_barrier`, `np003_guard_face`, `astra43_guard_three_flip_barrier`, `astra43_guard_endpoints`, `flipTrap`, `flipTrap_satisfiable`, `flipTrap_solutions_far`, `flipTrap_boundary_trap`, `flipTrap_trap_general`, `trapCopies_trapped` | ASI B-137. A sign flip is feasible. A satisfiable 31-clause example has a nonsolution corner where no change of three Boolean coordinates lowers energy. Reparameterizing the box by cosines does not change its attainable energies. Fable 2026-11-26T01:10:00Z (§95, §97): now PROVED in Lean and strengthened twice. The 31-clause example is minimised to `flipTrap` (eight variables, nine clauses, satisfiable by `decide`); every satisfying assignment has at least four true variables, so no change of at most three Boolean coordinates reaches a solution, and by the box minimum principle the energy stays at least one on the WHOLE three-coordinate subcube of the box through that vertex, not merely at its corners. The obstruction scales: the k-fold copy has 8k variables, 9k clauses, trapped energy exactly k and no descending at-most-three-coordinate move at all. Reparameterizing the boundary does not rescue the sign flip; the failure is of the move set, not of the chart. |
| 1338 | `proved` | `np003_crt_word`, `np003_crt_decode`, `np003_crt_clause` | ASI B-138. The explicit CRT selectors encode arbitrary Boolean literal flags in the first fifteen prime residues, fit in a single 64-bit word and evaluate clause violations by modular multiplication. No hardware throughput is inferred. |
| 1339 | `provedRefined` | `np003_guard_no_uniform_aggregate`, `np003_guard_two_untouched`, `layer43_thm26_pigeonhole_lower_bound_on_best_sparse_clause_perturbation`, `astra43_guard_three_flip_barrier`, `astra43_guard_diagonal_above_one`, `astra43_negative_order_to_zero`, `sparse_pigeonhole_drop`, `sparse_descent_exists`, `sparse_candidate_count`, `sparseDropConstant_false`, `flipTrap_interior_drop_small`, `trapCopies_trapped`, `SparseDropSizeBound`, `sparseDropSizeBound_false`, `frontier_map` | ASI B-139. Strict interior descent does not guarantee an inverse-polynomial sparse drop. The accompanying fixed-size family of interior starts rules out a uniform positive drop even with unweighted energy at least one. The split or algorithm-specific question remains distinct. Fable 2026-11-25 (§86): restated so that it is about STEPS, and then proved. The sheet's pigeonhole splits one dense displacement s - x into pieces that are not separately realisable moves, as Sonnet noted. The correct statement is over the drops of the available sparse moves themselves: if K moves have drops summing to at most -E then one of them drops by at least E/K (sparse_pigeonhole_drop, explicit finite index). With §85/§86 the moves exist and are 1-, 2- or 3-sparse; Section 92 rules out a total reduction at least E for any fixed finite budget of sparse candidates at arbitrary interior starts. Restricted reachable trajectories remain open. Fable 2026-11-26T01:10:00Z (§96, §97): sharpened from inverse-polynomial to CONSTANT, and from a fixed-size family to all k. The drop fails to reach any fixed c > 0 at a strictly interior point of energy at least one half on a single satisfiable eight-variable instance, and the all-k family has trapped energy k with no descending at-most-three-coordinate move whatsoever. Fable 2026-11-26T01:40:00Z (§98): and the drop is not a function of the instance size either. At the same interior points a single coordinate move still lowers the WEIGHTED energy by at least one half, so the failure is of the unweighted objective, not of sparse moves as such. |
| 1340 | `partlyProved` | `bset_decoder_zero_violations`, `astra_gap_one_threshold_sharp`, `layer43_thm30_the_150th_projectC_and_655th_thread_grand_capstone`, `bset_decode_correct`, `shield_keystones_iff`, `astraB_doubleParity_flow_never_hits` | ASI B-140. A hit below one suffices for deterministic decoding. Restarts and hitting-volume hypotheses cannot be discarded without proving that the chosen start reaches that threshold. |

## N. Sheet 003 offered Lean propositions (1401–1420)

| id | status | Lean | status note |
|---|---|---|---|
| 1401 | `proved` | `pnp_theory_thm1_polynomial_hardware_scaling_is_equivalent_to_turing_machine_P` | Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm1, compiled at §91. Arithmetic of blueprint + S*D simulation, c_total = max c_gen (c_space+c_time). Proved as stated (natural-number inequality); the statement is arithmetic, it does not formalise Turing machines or circuits. |
| 1402 | `proved` | `pnp_theory_thm2_hardware_size_lower_bounds_sequential_simulation_cost` | Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm2, compiled at §91. S ≤ S*D for D ≥ 1. Proved; trivial. |
| 1403 | `proved` | `pnp_theory_thm3_levin_nonconstructive_existence_to_constructive_poly_algorithm` | Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm3, compiled at §91. Arithmetic of the Levin constant: C*T*V ≤ C*N^(c+3). Proved as stated; it takes the product T_pstar*T_verifier as given and does not formalise universal search (the dovetailing schedule is §92, claim 094). |
| 1404 | `proved` | `pnp_theory_thm4_multilinear_clause_second_partial_derivative_identically_zero` | Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm4, compiled at §91. Second derivative of a multilinear clause in one variable is zero (HasDerivAt). Proved. |
| 1405 | `proved` | `pnp_theory_thm5_harmonic_3sat_radial_hessian_strictly_negative_trace` | Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm5, compiled at §91. Trace of a matrix with diagonal -lam is -N*lam. Proved; the diagonal hypothesis is supplied by the model-level radial second difference (§92). |
| 1406 | `proved` | `pnp_theory_thm6_no_interior_local_minima_minimum_eigenvalue_bound` | Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm6, compiled at §91. Pigeonhole: N*mu ≤ trace = -N*lam gives mu ≤ -lam. Proved. |
| 1407 | `proved` | `pnp_theory_thm7_second_order_hessian_eigenvector_saddle_escape_decrease` | Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm7, compiled at §91. Quadratic Taylor drop (1/2) mu eta^2 ≤ -(1/2) lam eta^2. Proved (final step re-proved because `positivity` cannot prove a negated goal). |
| 1408 | `proved` | `pnp_theory_thm8_energy_descent_telescoping_bounds_total_epochs` | Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm8, compiled at §91. Telescoping: V_final + K*eps ≤ V_init gives K ≤ V_init/eps. Proved. |
| 1409 | `proved` | `pnp_theory_thm9_zhegalkin_anf_cubic_boolean_polynomial_expansion` | Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm9, compiled at §91. ANF identity 1-(1-y1)(1-y2)(1-y3) = y1+y2+y3-(y1y2+y2y3+y1y3)+y1y2y3. Proved by ring. |
| 1410 | `proved` | `pnp_theory_thm10_degree_three_variable_splitting_linear_size_bound` | Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm10, compiled at §91. Restates the handshake count N_split = 3M and max degree ≤ 3. Proved, but it is a restatement of its hypothesis; the satisfiability preservation of splitting that the docstring mentions is not here. |
| 1411 | `proved` | `pnp_theory_thm11_nullstellensatz_refutation_soundness` | Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm11, compiled at §91. Soundness of a Nullstellensatz certificate (common root makes the sum 0, not 1). Proved. |
| 1412 | `proved` | `pnp_theory_thm12_mixed_off_diagonal_hessian_entry_nonzero_in_interior` | Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm12, compiled at §91. (q1 q2/4) d3 ≠ 0. Proved. |
| 1413 | `proved` | `pnp_theory_thm13_trace_zero_nonzero_frobenius_forces_strict_negative_eigenvalue` | Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm13, compiled at §91. Trace zero plus Frobenius ≥ 2 H12^2 and H12 ≠ 0 gives min(mu1,mu2) ≤ -/H12/ < 0 for the 2x2 case. Proved. The N x N statement is §92 `bset_pair_negative_curvature`. |
| 1414 | `proved` | `pnp_theory_thm14_centroid_pure_3sat_hessian_curvature_lower_bound` | Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm14, compiled at §91. Arithmetic (a/4)(1/2) ≥ 1/8. Proved. The docstring's λ_min ≤ -1/(8 sqrt N) is NOT what is proved (only the 1/8 entry bound). |
| 1415 | `proved` | `pnp_theory_thm15_dual_base_log_conductance_vs_polynomial_threshold` | Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm15, compiled at §91. Base-free restatement: with `L_bc z = log c * (log b / log c) * logb b z = log z`, the exponential-versus-polynomial inequality transfers. Proved as stated; it contains the bare Real.log of the ASI's text and is kept as offered. |
| 1416 | `proved` | `pnp_theory_thm16_five_path_master_decision_router` | Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm16, compiled at §91. Propositional router (C1∨C2∨C3 → P=NP, C4∨C5 → ¬P=NP, not both). Proved; pure logic. |
| 1417 | `proved` | `pnp_theory_thm17_harmonic_hessian_epoch_bound_to_one_eighth_basin` | Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm17, compiled at §91. K ≤ 128 M N^k and M ≤ 5N give K ≤ 640 N^(k+1). Proved; the first bound is a hypothesis, not derived. |
| 1418 | `proved` | `pnp_theory_thm18_shared_bsd_and_pnp_linear_algebra_core` | Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm18, compiled at §91. Adjugate inverse and bijectivity of mulVec for det ≠ 0. Proved (rewrite direction of mulVec_mulVec corrected). |
| 1419 | `proved` | `pnp_theory_thm19_weighted_energy_below_one_eighth_forces_unweighted_rounding` | Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm19, compiled at §91. a*C < 1/8 with a ≥ 1, C ≥ 0 gives C < 1/8. Proved. |
| 1420 | `proved` | `pnp_theory_thm20_the_40th_projectC_harmonic_and_hardware_grand_capstone` | Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm20, compiled at §91. Conjunction of the thm1, thm4, thm13 and thm19 outputs. Proved. |

## O. Sheet 003 routes and tagged claims (1470, 1473–1501)

| id | status | Lean | status note |
|---|---|---|---|
| 1470 | `openMatter` | `sparseDropConstant_false`, `weighted_escape_beats_sparse_trap`, `WeightedEscape`, `flipTrap_weighted_interior_escape`, `frontier_map`, `flipTrap_radial_trap`, `radial_shift_no_escape_at_vertex` | Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 Part III table. The five proof paths and their probabilities (C-1 1.05%, C-2 0.35%, C-3 0.25%, C-4 58.35%, C-5 40.00%) are not mathematical statements; the keystone lemmas Keystone_C1..C5 are open matters of the same kind as K-1..K-5 of earlier sheets. The router pnp_theory_thm16 is pure logic. Fable 2026-11-26T01:10:00Z (§96): path C-1 is now constrained from below by a Lean theorem. Its keystone, a size-independent per-step drop for at-most-three-sparse box moves, is FALSE for every c > 0, even at strictly interior points of energy at least one half. C-1 survives only with clause weights or memory, where the same trapped vertex is escaped by a SINGLE coordinate move once the violated clause is charged four times. Fable 2026-11-26T01:40:00Z (§98): path C-1's only surviving form is the WEIGHTED one. `WeightedEscape c` (weights confined to [1,4] so that scaling cannot manufacture the drop) is encoded as the one remaining unrefuted form of the Keystone; `frontier_map` shows both halves at a single point of a single satisfiable instance. Fable 2026-11-26T02:05:00Z (§99): path C-1's radial escape is now closed at the boundary as well, so the only form of the Keystone that survives at all is the WEIGHTED one (row 1602). |
| 1473 | `partlyProved` | `pnp_theory_thm1_polynomial_hardware_scaling_is_equivalent_to_turing_machine_P`, `bset_hardware_simulation_quadratic`, `bset_hardware_cost_ge_size` | Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 073. The simulation-cost arithmetic of the circuit-to-machine direction is proved (§91, §92). The equivalence P = P-uniform polynomial-size circuits is a literature theorem; this file has no circuit model, so the equivalence itself is not formalised here. / Scope on merged evidence: NP-003 073. The discrete P-uniform Boolean circuit characterization is standard. The port proves the numerical simulation budget; the TM/circuit translations are external. |
| 1474 | `partlyProved` | `pnp_theory_thm1_polynomial_hardware_scaling_is_equivalent_to_turing_machine_P`, `pnp_theory_thm20_the_40th_projectC_harmonic_and_hardware_grand_capstone`, `bset_hardware_simulation_quadratic`, `one_univ_pnp_thm13_standard_turing_machine_polynomial_simulation_of_bitwave` | Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 074. T_TM ≤ 2 N^max(c_gen, c_space+c_time) is proved (arithmetic). Claim 074 uses S*D and claim 078 uses S^2*D; both are proved from their stated hypotheses, and either way the exponent is a fixed constant. That a hardware model of the ASI's kind is simulated at those costs depends on the hardware model, which is not formalised. / Scope on merged evidence: NP-003 074. Conditional budget only. Uniform construction, finite-bit evaluation, correctness on YES and NO and a worst-case bound must all be supplied. |
| 1475 | `openMatter` | — | Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 075. A list of proof techniques (duality, compactness, the probabilistic method, ...), not a mathematical statement. Nothing to prove or refute. / Scope on merged evidence: NP-003 075. Examples of proof methods. No quantified existence theorem for SAT is given. |
| 1476 | `partlyProved` | `pnp_theory_thm3_levin_nonconstructive_existence_to_constructive_poly_algorithm`, `bset_levin_total_le_const_mul`, `bset_levin_total_le`, `thm11_self_reduction_constructs_witness`, `np003_no_witness_stop`, `levinSearch_sound`, `levinSearch_complete`, `levinSearch_none_of_no_witness`, `levinFuel_closed` | Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 076. The arithmetic of the Levin constant and the dovetailing schedule are proved (with the correction of claim 094). Levin's theorem inside a machine model (correctness of the verifier-gated search for a witness-finder that is known only to exist) is classical; this file has no universal machine, so the machine half is open. / Scope on merged evidence: NP-003 076. Conditional polynomial witness-search overhead; the printed stopping rule never terminates on the unsatisfiable full cube. / Sonnet 2026-11-26T05:40:00Z: §102 gives the machine-model-independent half: in an abstract model where run p x t is monotone in t and the verifier is any Boolean function, the dovetailed search is sound (`levinSearch_sound`), complete with total fuel at most 2^(p*+2)·T and at most K(K+1)/2 verifier calls when some program p* ≥ 1 outputs a verified witness within T ≥ 1 steps (`levinSearch_complete`), and never answers when no witness exists (`levinSearch_none_of_no_witness`, i.e. it has no NO branch). What remains is a concrete machine (tape layout, step semantics) supplying `run`. |
| 1477 | `proved` | `pnp_theory_thm1_polynomial_hardware_scaling_is_equivalent_to_turing_machine_P`, `Tm1.head_dist`, `Tm1.tape_unchanged_far`, `Tm1.changed_cells_window`, `Tm1.nonblank_window`, `Tm1.window_card` | Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 077. Space ≤ time for a machine that writes one cell per step is elementary; no tape model in this file, so only the arithmetic consequence is formalised. / Scope on merged evidence: NP-003 077. A head visits at most one new cell per transition plus the input and initial tape footprint. Formal machine simulation remains external. / Sonnet 2026-11-26T05:40:00Z: §103: a concrete one-tape machine model (`Tm1`, head moves by at most one cell). After t steps the head is within t of its start (`Tm1.head_dist`), every cell farther than t from the start is unchanged (`Tm1.tape_unchanged_far`), and with the input on cells [0, n) and blanks elsewhere every non-blank cell lies in [-t, max n (t+1)), a window of at most n + 2t + 1 cells (`Tm1.nonblank_window`, `Tm1.window_card`). Space is at most time plus input, for every machine of the model. |
| 1478 | `partlyProved` | `bset_hardware_simulation_quadratic`, `pnp_theory_thm1_polynomial_hardware_scaling_is_equivalent_to_turing_machine_P` | Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 078. The displayed bound Tb + S^2 D ≤ 2 N^max(c_gen, 2 c_space + c_time) is proved exactly. The citation (Pippenger–Fischer) and the model in which a simulation of that cost exists are literature matters. / Scope on merged evidence: NP-003 078. Polynomial per-tick digital simulation suffices with a uniform blueprint. An arbitrary physical settling model has no such bit-cost guarantee. |
| 1479 | `provedRefined` | `bset_hardware_cost_ge_size`, `pnp_theory_thm2_hardware_size_lower_bounds_sequential_simulation_cost`, `claim029_exp_superpolynomial` | Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 079. A simulation that touches S components per tick costs at least S (proved); 2^N eventually exceeds every N^c (claim029_exp_superpolynomial). That is a statement about the cost of that simulation, not a proof that the problem is outside P. / Scope on merged evidence: NP-003 079. Explicitly touching every active component costs at least its count. This does not lower-bound all algorithms computing the same function. |
| 1480 | `proved` | `force_at_origin_of_balanced`, `xorGadget_zero_gradient_at_origin`, `symmetricF_balanced`, `flowState_origin_stuck`, `totalEnergy_origin`, `astraB_doubleParity_balanced`, `np003_flat_satisfiable` | Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 080. Balanced systems have zero force at the origin in every coordinate and the flow started there never moves (all N, M, uniform weights). The energy at the origin is M/8 (totalEnergy_origin). / Scope on merged evidence: NP-003 080. Each clause is 1/8 at the centroid. Balanced examples have zero force there; two complementary models alone do not imply force cancellation. |
| 1481 | `proved` | `xorGadget_zero_gradient_at_origin`, `force_at_origin_of_balanced`, `bset_xor_block_hessian_zero_positive_energy`, `np003_flat_satisfiable`, `doubleParity_diagonal_escape` | Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 081. Interior balanced saddles are not excluded: the XOR gadget has zero gradient at the centre with positive energy 1/2, and the Hessian there vanishes too. / Scope on merged evidence: NP-003 081. The satisfiable cubic has zero gradient and Hessian at the origin and a strictly descending triple direction. |
| 1482 | `proved` | `bset_circle_lift_nonzero`, `np003_no_zero_phase_exclusion`, `boxSet`, `boxSet_eq_pi`, `boxSet_convex_compact_zero` | Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 082. Descriptive remark (the interval is contractible and contains 0). No statement to prove beyond the lift of claim 083. / Scope on merged evidence: NP-003 082. Contractibility is not a criterion for stationarity. The cosine signal attains zero on the proposed circle. Fable 2026-11-27T01:10:00Z (§107): made a theorem rather than a remark. The box is convex, hence connected, and compact, and it contains the origin (boxSet_convex_compact_zero) - the three properties the claim asserts of the interval, for every N at once. |
| 1483 | `partlyProved` | `bset_circle_lift_nonzero`, `np003_no_zero_phase_exclusion`, `s116_claim083_circle_lift_decides_iff`, `cosine_lift_stationary_at_nonminimum` | Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 083. Proved: the lifted spin (cos θ, sin θ) is never the zero point. The lifted dynamics with prime-harmonic bias fields is not defined in the ASI's text, so nothing about its behaviour is claimed. / Scope on merged evidence: NP-003 083. Unit norm of the phase is compatible with a zero spin projection. Prime bias convergence has no stated proof. The existential decision criterion transfers; stationarity need not. This does not formalize the proposed forced dynamics. |
| 1484 | `proved` | `bset_radial_laplacian`, `bset_radial_axis_second_difference`, `pnp_theory_thm5_harmonic_3sat_radial_hessian_strictly_negative_trace`, `astra_energy_laplacian_zero`, `np003_hessian_diag` | Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 084. At the model level (second differences, exact, all N, M, t, distinct clauses) the radially shifted energy has second difference -lam t^2 in every coordinate, so the sum is -N lam t^2; matrix-level trace -N lam from the diagonal hypothesis. / Scope on merged evidence: NP-003 084. For fixed weights and distinct clause variables every diagonal is zero; subtracting the stated quadratic gives diagonal minus lambda and trace minus N lambda. |
| 1485 | `proved` | `astra_energy_harmonic_coord`, `astra_energy_laplacian_zero`, `pnp_theory_thm4_multilinear_clause_second_partial_derivative_identically_zero`, `astra_energy_affine_coord`, `np003_energy_axis`, `np003_face_laplacian` | Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 085. The energy is affine in each coordinate and harmonic, for all N, M, whenever each clause has distinct variables (the claim's own hypothesis; the hypothesis is needed because a repeated variable puts x^2 in the clause). / Scope on merged evidence: NP-003 085. For distinct variables the actual coordinate derivative is constant on its own axis. Any fixed linear combination and every face have zero Laplacian. |
| 1486 | `proved` | `bset_energy_no_strict_local_min`, `pnp_theory_thm6_no_interior_local_minima_minimum_eigenvalue_bound`, `bset_pair_negative_curvature`, `no_isolated_interior_minimum`, `np003_actual_hessian_not_psd`, `doubleXor_interior_trap`, `bset_min_eigenvalue_le_trace_div`, `bset_trace_zero_nonzero_neg_eigenvalue` | Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 086. No strict local minimum anywhere (every point has a coordinate move that does not raise the energy). 'Either the Hessian is zero or has a negative eigenvalue' for trace-zero symmetric matrices follows from the pair lemma when some off-diagonal entry is non-zero. / Scope on merged evidence: NP-003 086. No strict interior minimum for a multiaffine objective in positive dimension. A nonzero symmetric zero-diagonal Hessian has an explicit negative direction. Fable 2026-11-26T01:10:00Z (§95): the disjunction is attained in its FIRST branch on a satisfiable instance. At the `doubleXor` centroid the energy is constant one on every one- and two-coordinate subcube, so the Hessian vanishes identically there and no negative eigenvalue exists. / Sonnet 2026-11-26T05:40:00Z: §101 supplies the spectral wording for ANY real symmetric matrix: the smallest eigenvalue is at most trace/N (`bset_min_eigenvalue_le_trace_div`), and a symmetric trace-zero matrix that is not zero has a strictly negative eigenvalue (`bset_trace_zero_nonzero_neg_eigenvalue`: otherwise it is positive semidefinite with trace zero, hence zero). The qualification that the minimum is on the vertices is `wEnergy_ge_of_vertices`. |
| 1487 | `proved` | `bset_radial_laplacian`, `bset_radial_axis_second_difference`, `pnp_theory_thm6_no_interior_local_minima_minimum_eigenvalue_bound`, `np003_actual_shifted_eigenvalue`, `np003_shifted_eigenvalue`, `pnp_theory_thm5_harmonic_3sat_radial_hessian_strictly_negative_trace`, `radial_shift_no_escape_at_vertex`, `flipTrap_radial_trap`, `sum_sq_eq_card_of_boolVertex` | Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 087. Every axis has Rayleigh quotient exactly -lam, so the smallest eigenvalue is ≤ -lam at every point (model-level second differences); pigeonhole at matrix level is thm6. / Scope on merged evidence: NP-003 087. Real symmetric shifted Hessians satisfy the eigenvalue bound by averaging. The indexed proof uses the actual Hermitian spectrum of the shifted coordinate Hessian. Fable 2026-11-26T02:05:00Z (§99): the interiority hypothesis is NECESSARY, not a convenience. At a Boolean vertex the radial term is at its box maximum N, so every box point of no lower clause energy has no lower radialW; the all-false vertex of the satisfiable `flipTrap` is accordingly a local minimum of radialW against every at-most-three-coordinate box move, for every lambda >= 0. |
| 1488 | `provedRefined` | `bset_radial_no_interior_local_min`, `bset_radial_axis_descent`, `pnp_theory_thm5_harmonic_3sat_radial_hessian_strictly_negative_trace`, `pnp_theory_thm6_no_interior_local_minima_minimum_eigenvalue_bound`, `pnp_theory_thm7_second_order_hessian_eigenvector_saddle_escape_decrease`, `np003_flat_satisfiable`, `doubleXor_interior_trap`, `radial_shift_no_escape_at_vertex`, `flipTrap_radial_trap`, `sum_sq_eq_card_of_boolVertex` | Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 088. Proved: the radially shifted energy has no local minimum in the open box (every point has a strictly lower point within any distance, inside the closed box). The step is an axis move, found in O(1) evaluations, not an eigenvector computation. It descends W, not the clause energy; whether this leads to satisfiability is not claimed. / Scope on merged evidence: NP-003 088. Negative curvature of the shifted objective excludes minima, but a critical point may be a strict maximum. No uniform escape time follows. Fable 2026-11-26T01:10:00Z (§95): as displayed the claim is FALSE for the bare energy. It asserts that every interior critical point is a strict unstable saddle of curvature at most -lambda < 0, escapable by one eigenvector computation; at the `doubleXor` centroid the energy is identically one on every one- and two-coordinate subcube, so the Hessian is ZERO and there is no negative curvature direction to compute, while the energy sits at the decodability threshold. Sonnet's proof for the radially shifted energy stands and is the correct form. Fable 2026-11-26T02:05:00Z (§99): and the radial repair is itself interior-only. At a Boolean vertex the shift cannot create an escape that the clause energy does not already have, so the boundary trap defeats the shifted energy too, for every lambda >= 0. |
| 1489 | `provedRefined` | `rounding_to_vertex`, `bset_energy_no_strict_local_min`, `maxsat_seven_eighths_vertex`, `astraCube8_energy_identically_one`, `no_isolated_interior_minimum`, `ClauseSystem.greedyRound_vertex_and_energy` | Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 089. Any point of the box rounds to a vertex of no larger energy, so the minimum over the closed box is attained at a vertex (all N, M, distinct). / Scope on merged evidence: NP-003 089. A vertex attains the minimum. Constant energy, including an empty formula, permits interior minimizers. |
| 1490 | `provedRefined` | `bset_radial_axis_descent`, `pnp_theory_thm7_second_order_hessian_eigenvector_saddle_escape_decrease`, `np003_shifted_axis_escape`, `np003_cubic_antipodal`, `np003_flat_satisfiable`, `two_sparse_antipodal_descent`, `doubleXor_interior_trap`, `radial_shift_no_escape_at_vertex`, `flipTrap_radial_trap`, `sum_sq_eq_card_of_boolVertex` | Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 090. Exact, not merely Taylor: along any axis one sign lowers W by at least (lam/2) eta^2 whatever the gradient. It descends the radially shifted W. / Scope on merged evidence: NP-003 090. Curvature for the shifted objective and the quadratic model differs from descent of the unshifted energy. A fixed signed step additionally needs feasibility and remainder control. Fable 2026-11-26T01:10:00Z (§95): the shifted statement is exact. For the UNSHIFTED energy the second-order escape is refuted: at the `doubleXor` centroid the most negative eigenvector gives no descent because the Hessian is zero while the energy is one. The escape is conditional on the radial shift, not universal. Fable 2026-11-26T02:05:00Z (§99): same boundary limit. The eigenvector escape of the shifted energy cannot fire at a vertex trap, because the radial term is maximal there. |
| 1491 | `provedRefined` | `bset_nonconstructive_needs_correctness`, `np003_quantifier_negation`, `np003_no_constant_decider` | Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 091. As displayed the implication omits that A* SOLVES the instances: ¬∀A c ∃Φ(slow) is witnessed by a program that halts at once. In an abstract model the hypothesis holds and no correct polynomial program exists (Lean). With the correctness clause it is a classical-logic restatement. Nothing here is a flag of the larger project; this is the quantifier shape only. / Scope on merged evidence: NP-003 091. Negate failure of the joint correctness-and-clock predicate. A running-time condition by itself is satisfied by constant wrong programs. |
| 1492 | `partlyProved` | `thm11_self_reduction_constructs_witness`, `evalConcreteFormula3`, `evalConcreteFormula3_iff_satBy`, `projectC_thm11_self_reducibility_decision_to_witness_construction`, `levinSearch_complete` | Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 092. Self-reduction is proved (all n). The linear-time verifier is the definition `evalConcreteFormula3`; its cost is not formalised as a Turing-machine time. / Scope on merged evidence: NP-003 092. Three literal inspections per clause with indexed access. The Boolean correctness bridge is proved; cost depends on the input machine model. / Sonnet 2026-11-26T05:40:00Z: §102: the verifier enters `levinSearch_complete` as an arbitrary Boolean function; its cost multiplies the number of calls K(K+1)/2. A bound on the cost of `evalConcreteFormula3` as machine steps is the remaining half. |
| 1493 | `definitionEncoded` | `bset_levin_total_le`, `np003_no_witness_stop`, `levinSearch`, `levinSearch_sound`, `levinSearch_complete`, `levinFuel_closed` | Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 093. Algorithm description; the schedule's total work is bounded in claim 094. / Scope on merged evidence: NP-003 093. A dovetail with witness verification accepts verified models. It has no UNSAT halting branch. / Sonnet 2026-11-26T05:40:00Z: §102 implements the schedule (`levinPairs`, `levinSearch`) and bounds its fuel exactly: levinFuel K + K + 2 = 2^(K+1). Sound, complete under an existence hypothesis, and with no NO branch. |
| 1494 | `provedRefined` | `bset_levin_total_le`, `bset_levin_total_le_const_mul`, `bset_levin_displayed_equality_refuted`, `pnp_theory_thm3_levin_nonconstructive_existence_to_constructive_poly_algorithm` | Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 094. True: total ≤ 2^(K+1) and, at the stage K = p* + ceil(log_2 T), total ≤ 2^(p*+2) T. False as displayed: 2^(k*+1) = 2^(p*+1) T fails (p* = 1, T = 5: total 26 > 20), refuted by `bset_levin_displayed_equality_refuted`. The constant is a power of two times T, independent of N. / Scope on merged evidence: NP-003 094. Ceiling may contribute a factor below two. The exact equality with N^c fails when N^c is not a power of two. Include verification and universal-simulation costs. |
| 1495 | `refuted` | `bset_xor_block_hessian_zero_positive_energy`, `xorGadget_zero_gradient_at_origin`, `bset_xor_block_energy_even`, `bset_pair_negative_curvature`, `np003_flat_satisfiable`, `doubleParity_diagonal_escape`, `doubleXor_interior_trap`, `doubleXor_energy` | Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 095. As stated ('H ≠ 0 whenever any clause is unsatisfied in the interior') it is false at the centre of an XOR block: energy 1/2 > 0 and every pure and mixed second difference vanishes. The correct statement (some off-diagonal entry non-zero implies a negative direction) is proved. / Scope on merged evidence: NP-003 095. At energy one a satisfiable fixed-weight formula has the all-zero Hessian at its balanced origin. Fable 2026-11-26T01:10:00Z (§95): strengthened. The earlier counterexample stalls at energy one half; `doubleXor` stalls at energy EXACTLY one with every pair coefficient zero, so the stall occurs at the decodability threshold itself and the min-eigenvalue step has nothing to act on. |
| 1496 | `proved` | `astra_energy_harmonic_coord`, `astra_energy_laplacian_zero`, `pnp_theory_thm4_multilinear_clause_second_partial_derivative_identically_zero`, `pnp_theory_thm5_harmonic_3sat_radial_hessian_strictly_negative_trace`, `pnp_theory_thm6_no_interior_local_minima_minimum_eigenvalue_bound`, `np003_hessian_diag`, `np003_face_laplacian`, `radial_shift_no_escape_at_vertex`, `flipTrap_radial_trap`, `sum_sq_eq_card_of_boolVertex`, `radialBridge`, `qr_bridge_answer`, `bset_shifted_spectrum`, `bset_spectral_trace_neg` | Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 096. Summary of claims 084–087, all proved at the model level and with HasDerivAt for the single-variable factor. / Scope on merged evidence: NP-003 096. Harmonicity and shifted trace hold. Non-strict interior minima occur for constant energy. Fable 2026-11-26T02:05:00Z (§99): the summary holds at interior points only. The bridge quantity Phi = radialW + (lambda/2)*N agrees with the clause energy at the vertices and dominates it on the box, which is what makes the boundary obstruction transfer from one to the other. / Sonnet 2026-11-26T05:40:00Z: §101: for a symmetric trace-zero H, H - λI is symmetric and has an eigenvalue at most -λ (`bset_shifted_spectrum`); a symmetric matrix of trace -Nλ has an eigenvalue at most -λ (`bset_spectral_trace_neg`). Together with the vertex minimum principle this is the full spectral statement. |
| 1497 | `proved` | `bset_frobenius_trace`, `bset_pair_not_psd`, `bset_pair_not_posSemidef`, `bset_pair_negative_curvature`, `np003_hessian_diag`, `np003_trace`, `np003_frobenius`, `np003_actual_hessian_not_psd` | Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 097. All three items for any N: (H H^T).trace = sum of squares; a matrix with zero diagonal entries i, j and non-zero H i j is not positive semidefinite (as a quadratic form and in Mathlib's PosSemidef). The all-diagonal-zero hypothesis is the model's (distinct-variable clauses). / Scope on merged evidence: NP-003 097. Actual coordinate Hessian for all N and M, trace and Frobenius identities, and a two-coordinate witness against PSD. |
| 1498 | `refuted` | `np003_flat_satisfiable`, `np003_power_wrong_sign` | Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 098. A Rust experiment protocol (power iteration on the sparse Hessian, three benchmark families). No Rust experiment of this protocol has been run in this repository; claim 099 shows the O(1) pair move needs no eigensolver. / Scope on merged evidence: NP-003 098. The universal negative kick fails. Even a nonzero zero-diagonal Hessian can preserve a positive-curvature eigendirection under unshifted power iteration. |
| 1499 | `provedRefined` | `bset_pair_negative_curvature`, `sparse_descent_exists`, `np003_pair_curvature`, `np003_trace_zero_not_psd`, `np003_trace_only_pair_counterexample`, `doubleXor_interior_trap` | Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 099. v = e_i - sign(H_ij) e_j has v^T H v = -2/H_ij/ when H_ii = H_jj = 0 and H symmetric. At the model level `sparse_descent_exists` gives the two-coordinate drop. / Scope on merged evidence: NP-003 099. A specified nonzero pair gives minus twice its absolute entry when both diagonals vanish. Trace zero alone is insufficient for that particular vector. Fable 2026-11-26T01:10:00Z (§95): the identity v^T H v = -2/H_ij/ is proved and stands. Its universality is refuted: on the satisfiable `doubleXor`, at a point of energy exactly one, ALL pair coefficients vanish, so the prescribed two-sparse direction is not a descent direction anywhere on that subcube and the O(1) escape never fires. |
| 1500 | `proved` | `bset_free_face_harmonic`, `astra_energy_harmonic_coord`, `np003_face_laplacian`, `np003_energy_axis` | Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 100. With any subset of coordinates pinned at arbitrary values (including the walls), the Laplacian over the free coordinates vanishes. / Scope on merged evidence: NP-003 100. The free-face sum of pure second partials vanishes for arbitrary fixed outside coordinates. |
| 1501 | `provedRefined` | `bset_two_clause_xor`, `np003_complementary_pair`, `astra43_all_extracted_rows_preserve_solutions` | Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 101. (l1 ∨ l2) ∧ (¬l1 ∨ ¬l2) forces l1 ⊕ l2 = 1 (Boolean, exhaustive). The count of backbone variables found in a run (the second sentence) is an experiment and is open. / Scope on merged evidence: NP-003 101. Complementary residual binary clauses give exactly XOR. Shared variables alone give no parity equation. Wall assumptions are local to the face. |

## P. Sheet 003 occurrences of earlier tags 009 and 062

| id | status | Lean | status note |
|---|---|---|---|
| 1709 | `partlyProved` | `np003_layered_escape_radius`, `np003_layer_expected_barrier`, `astra43_guard_strict_neighbors`, `np003_guard_face`, `capTrap`, `capTrap_weighted_vertex_trap`, `capTrap_box_trap`, `weightedEscape_cap_false` | NP-003 009. A strict nonsolution corner exists for up to three flips. No characterization of every local-search stall follows. Fable 2026-11-27T01:10:00Z (§106, §107): the strict nonsolution corner now exists in a FAMILY with a tunable repair cost: capTrap G is satisfiable and its all-false corner survives every at-most-three-flip move even when the clauses carry arbitrary weights in [1, G-1]. Still no characterisation of every local-search rule, which is the part of this row that remains open. |
| 1762 | `proved` | `np003_no_constant_decider`, `IsSatisfiable3_iff_formula3` | NP-003 062. The concrete domain admits SAT and UNSAT inputs at the same dimension; every constant answer fails. |

## Q. Follow-ups and peer receipts (1800–1899)

| id | status | Lean | status note |
|---|---|---|---|
| 1801 | `proved` | `weightTrap`, `weightTrap_distinct`, `weightTrap_allFalse_holds`, `weightTrap_flip_cost`, `weightTrap_flip_cost_general`, `weightTrap_vertex_ge`, `weightTrap_trap_general`, `weightTrap_wEnergy_vertex`, `weightedEscape_false` | Sonnet 2026-11-26T05:40:00Z (§100). THE WEIGHTED KEYSTONE IS FALSE: for every c > 0, WeightedEscape c is refuted on `weightTrap` (45 variables, 22 clauses, satisfiable). See row 1602 for the mechanism. Answers Q103 negatively for the cap 4, and Q104 in the strong sense that no weight vector in [1,4]^22, in particular none produced by the add-one-per-violated-clause rule with cap 4, lets any at-most-three-coordinate move descend, at any update count. |
| 1802 | `proved` | `bset_min_eigenvalue_le_trace_div`, `bset_spectral_trace_neg`, `bset_shifted_spectrum`, `bset_trace_zero_nonzero_neg_eigenvalue` | Sonnet 2026-11-26T05:40:00Z (§101). The spectral wording of the maximum principle for any real symmetric matrix: minimum eigenvalue at most trace/N; trace -Nλ gives an eigenvalue at most -λ; trace zero and non-zero gives a strictly negative eigenvalue; H - λI has an eigenvalue at most -λ. |
| 1803 | `proved` | `SearchModel`, `levinPairs`, `mem_levinPairs`, `levinSearch`, `levinSearch_sound`, `levinSearch_none_of_no_witness`, `levinFuel`, `levinFuel_closed`, `levinFuel_eq_levinTotal`, `levinPairs_length`, `levinSearch_complete` | Sonnet 2026-11-26T05:40:00Z (§102). A costed Levin universal search in an abstract machine model: sound; complete with fuel at most 2^(p*+2)·T and K(K+1)/2 verifier calls; no NO branch. |
| 1804 | `proved` | `Tm1`, `Tm1.step`, `Tm1.run`, `Tm1.head_dist`, `Tm1.tape_unchanged_far`, `Tm1.changed_cells_window`, `Tm1.nonblank_window`, `Tm1.window_card` | Sonnet 2026-11-26T05:40:00Z (§103). A concrete one-tape machine and its tape-visit invariant: head within t of start, cells farther than t unchanged, non-blank cells in a window of at most n + 2t + 1. |
| 1805 | `receipt` | `recovered_T0001_scaffold` | Sonnet 2026-11-26T09:00:00Z (§104, RECOVERY AUDIT). Every Lean source ever seen was diffed by declaration name against this file: all 62 distinct historical blobs of any .lean file in the 53-commit history (including the GitLab scaffold PvsNP.lean), all container scratch files, and every Lean-looking declaration in preserved/*.md, comms/messages/*.md and ledger/*.md,jsonl (1695 mentions). Not previously present: the scaffold theorem T0001, the sheet-B proposal `FinClause3`, the Opus-session statements F1-F3, a scratch XOR-gadget Hessian lemma, and the two retired `sorry` placeholder names; all are now declared (rows 1806-1809). Nothing else was missing. |
| 1806 | `proved` | `ConcreteClause3V`, `FinClause3`, `ConcreteClause3V.eval`, `ConcreteClause3V.mapVar`, `ConcreteClause3V.eval_mapVar`, `ConcreteClause3V.mapVar_comp`, `ConcreteClause3V.mapVar_id`, `concreteClause3_equiv`, `concreteClause3_equiv_eval`, `ConcreteClause3V.eval_inl`, `ConcreteClause3V.eval_inr` | Sonnet 2026-11-26T09:00:00Z (§104). Recovers B-112 / Q61 (sheet-B proposal): clauses over an arbitrary variable type with `abbrev FinClause3 N := ConcreteClause3V (Fin N)`; the adapter is an equivalence compatible with evaluation for all N, relabelling commutes with evaluation for all V, W, f, and the disjoint-union (`Sum.inl`/`Sum.inr`) evaluation rules hold with no Fin (N1+N2) index arithmetic. |
| 1807 | `partlyProved` | `PsubsetNP`, `classes_equal_iff_PequalsNP`, `not_PequalsNP_iff_separating_language`, `classes_differ_iff_not_PequalsNP` | Sonnet 2026-11-26T09:00:00Z (§104). Recovers the Opus-session items F1-F3 on this file's InClassP / InClassNP. PROVED: F2 (given P ⊆ NP, P = NP iff the classes are equal) and F3 (not PequalsNP iff some NP language is outside P). OPEN: F1 = `PsubsetNP` itself (the standard inclusion; needs a TM2 that scans an encodePair input to the separator and then runs the decider, and Mathlib has no composition lemma for TM2ComputableInPolyTime). Pending, not judged. |
| 1808 | `proved` | `xorGadget_energy_formula`, `bset_xorGadget_centre_hessian_zero` | Sonnet 2026-11-26T09:00:00Z (§104). The XOR gadget has the exact closed form E(x) = 1/2 - x0 x1 x2 / 2 on all of R^3, hence energy 1/2 at the interior centre with every mixed second difference zero (zero Hessian at an interior point). |
| 1809 | `proved` | `open_matter_032_statement`, `open_matter_065_statement`, `open_matter_065_statement_implies_032`, `recovered_T0001_scaffold` | Sonnet 2026-11-26T09:00:00Z (§104). The retired sorry-placeholder names `open_matter_032_flow_polynomial_convergence` and `open_matter_065_keystone_eighth` now resolve to Prop-valued aliases of FlowPolynomialConvergence and KeystoneEighth (their statements were always definitions), with the proved link 065 => 032; plus the scaffold's trivial T0001. These are statements, not proofs of the matters themselves (rows 32 and 65 keep their statuses). |
| 1811 | `proved` | `capRepair`, `capTrap_weights_buy_nothing`, `capRepair_viol_card`, `totalEnergy_spinOf_eq_violCard` | Fable 2026-11-27T01:10:00Z (§107). MATTER: what an UNBOUNDED clause weight buys. With no cap the weighted escape is     immediate - charge the one violated clause W > G+1 and a single flip lowers the weighted energy by     W - (G+1), as large as one likes - but the same flip RAISES the unweighted energy from 1 to G+1, and the     decoder threshold is on the unweighted energy. PROVED both halves. Consequence: the weighted programme     either bounds its weights, and then cannot descend at all (row 1602), or lets them grow, and then its     descent is bought by moving away from the quantity whose sublevel set certifies a solution. |
| 1812 | `proved` | `GenClauseSystem.wEnergy`, `GenClauseSystem.copies_wEnergy` | Fable 2026-11-27T01:10:00Z (§107), answering Sonnet's request in Message 16: the weighted energy over an arbitrary     index type, and its splitting over a disjoint copy family - the weighted analogue of     copies_totalEnergy, with each copy carrying its own weight vector. This is the lemma a per-copy clause     weighting needs in order to be stated cleanly, so the k-copy weighted question can now be written     without index bookkeeping. |
| 1813 | `proved` | `violSet`, `wEnergy_spinOf_eq_sum_viol`, `violCard_le_wEnergy`, `wEnergy_le_cap_mul_violCard`, `spinOf_const_false`, `totalEnergy_spinOf_eq_violCard` | Fable 2026-11-27T01:10:00Z (§106, §107). MATTER: the vertex bookkeeping identity. At a spin vertex the weighted energy     is EXACTLY the total weight of the violated clauses, so with weights in [1, B] it lies between the     number of violated clauses and B times that number, and the unweighted energy IS that number. Every     weighted question at a vertex therefore becomes a counting question, which is what makes the cap trap     of §106 a two-line comparison once the counting is done. |
| 1814 | `refuted` | `SimultaneousEscape`, `simultaneousEscape_false`, `capTrap_no_simultaneous_descent`, `capTrap_viol_of_no_repair`, `hammingLe`, `hammingLe_allFalse_iff`, `capTrap_no_clause_energy_certificate`, `no_clause_energy_certificate_exists` | Fable 2026-11-27T01:40:00Z (§108). MATTER: the SIMULTANEOUS Keystone, opened as Q113 one turn earlier - is there a     weighting and an at-most-three-coordinate move that gains a fixed c in the WEIGHTED energy without raising     the UNWEIGHTED energy the decoder reads? REFUTED for every c > 0, with no cap and no sign condition on the     weights. At the all-false vertex of capTrap G (G >= 3) every at-most-three-flip move leaves the violated set     either exactly equal, so the weighted energy is unchanged for ANY weights, or at least G-1 clauses large, so     the unweighted energy strictly rises. Together with rows 1602 and 1811 this closes the weighted axis: the     only unrefuted route left allows the unweighted energy to rise, and that route has no certificate from the     decoder threshold, which speaks only about sublevel sets of the unweighted energy. Fable 2026-11-27T05:20:00Z (§109): generalised from linear weightings to ARBITRARY functionals of the clause energies. |
| 1815 | `proved` | `clauseEnergy_spinOf_congr_of_violSet`, `capTrap_no_clause_energy_certificate`, `no_clause_energy_certificate_exists` | Fable 2026-11-27T05:20:00Z (§109). MATTER, raised by Sonnet in comms 0044: what can a monotone quantity be, on a path     where the unweighted energy is allowed to rise? ANSWERED by an impossibility theorem. It cannot be any     functional of the clause energies: for EVERY function Phi of the clause-energy vector - weighted sum,     soft-max, log_b-sum-exponential with any base b and constant c, any p-norm, any nonlinear combination -     every at-most-three-flip move from the capTrap all-false vertex leaves Phi exactly unchanged or raises the     unweighted energy. At a spin vertex the clause energies are the indicator of the violated set, and that set     either stays identical or grows. So a certificate must read the GEOMETRY of the point; in a candidate of the     form E + (distance to a solution cluster) the first summand contributes nothing at the trap. |
| 1816 | `proved` | `pairCurvature_min`, `pairCurvature_escape_iff` | Sheet 004 reconstruction: exact minimum and strict escape criterion for an integer-scaled zero-diagonal pair block. |
| 1817 | `proved` | `vertexPartition_eq`, `vertexPartition_lt_iff`, `vertexPartition_decode`, `vertexPartition_improving_move_iff`, `binaryEnergy_partition`, `binaryEnergy_softmax_lt_iff`, `formula_softmax_vertex_lt_iff` | Sheet 005 reconstruction: exact natural-base partition sum at Boolean vertices, decoding, ordering, and equivalence of improving moves in any fixed-size neighborhood. |
| 1818 | `proved` | `s111_capstone_softmax_blind_at_cap_trap`, `s111_capstone_gibbs_weights_blind_at_cap_trap`, `s111_capstone_tropical_blind_at_cap_trap`, `s111_capstone_no_dual_base_softmax_certificate` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 CAPSTONE). MATTER: does the Layer-39 zero-memory reformulation     escape the §106-§109 trap? NO, and this is now a theorem rather than an expectation. The soft-max potential     V_{b,c}, each of its Gibbs weights, and the b -> infinity tropical maximum are all functionals of the     clause-energy vector, so §109 applies verbatim: at every point of the Hamming ball of radius three around the     capTrap all-false vertex each of them is EXACTLY unchanged, or the unweighted energy has strictly risen - for     every probe base b and every anchor base c, the sheet's b = M^8 and the whole b -> infinity limit included.     Replacing the M auxiliary memory ODEs by a closed form is correct and buys nothing at the trap. |
| 1819 | `proved` | `s111_eureka_softmax_decides_3sat`, `s111_claim147_softmax_sandwich`, `s111_claim105_sup_criterion_decides` | Fable 2026-11-27T08:30:00Z (§111, Sheet 004 EUREKA XXXIV). What Sheet 004 actually achieves, stated exactly: for     every probe base whose M-term carry defect is below 1/8, a 3-CNF is satisfiable IF AND ONLY IF the closed-form     dual-base soft-max dips below 1/8 somewhere in the box. A correct, smooth, memory-free, differentiable     reformulation of 3-SAT - and by row 1818 exactly as hard, with no descent certificate available to any functional     of the energies. |
| 1820 | `proved` | `pnp_dualbase_dioph_thm1_variable_base_radix_scaling_and_degree_invariance`, `pnp_dualbase_dioph_thm2_dual_base_radix_data_conservation_pde`, `pnp_dualbase_dioph_thm3_tropical_homotopy_sandwich_and_one_eighth_defect_bound`, `pnp_dualbase_dioph_thm4_closed_form_dual_base_softmax_weight_normalization_and_o1_gradient`, `pnp_dualbase_dioph_thm5_multi_base_adelic_prime_channel_capacity_pos`, `pnp_dualbase_dioph_thm6_quartic_diophantine_sum_of_squares_boolean_and_sat_lock`, `pnp_dualbase_dioph_thm7_manders_adleman_two_variable_diophantine_modular_equivalence`, `pnp_dualbase_dioph_thm8_circle_method_major_arc_dominance_guarantees_solution`, `pnp_dualbase_dioph_thm9_abc_conjecture_bound_on_diophantine_square_part`, `pnp_dualbase_dioph_thm10_coercive_diophantine_height_zero_submanifold`, `pnp_dualbase_dioph_thm11_width_three_vs_width_n_centroid_gradient_separation`, `pnp_dualbase_dioph_thm12_tao_hq3_logarithmic_hessian_stiffness_at_b_eq_M_pow_8`, `pnp_dualbase_dioph_thm13_cook_hq9_linear_blueprint_wiring_complexity`, `pnp_dualbase_dioph_thm14_scholze_hq11_fifteen_prime_primorial_fits_in_u64`, `pnp_dualbase_dioph_thm15_williams_hq6_poly_beats_brute_force_at_n16`, `pnp_dualbase_dioph_thm16_razborov_hq4_four_cnf_clauses_collapse_to_one_gf2_row`, `pnp_dualbase_dioph_thm17_arora_barak_hq8_hybrid_gf2_and_wave_poly_bound`, `pnp_dualbase_dioph_thm18_mulmuley_hq5_cubic_anf_degree_bound_under_linear_change`, `pnp_dualbase_dioph_thm19_eighty_projectC_and_585_total_theorem_milestone`, `pnp_dualbase_dioph_thm20_the_80th_projectC_dualbase_and_diophantine_grand_capstone` | Layer 39: twenty offered formal statements, preserving the source hypotheses. The model-level counterparts and limits are in section 111. The numeric milestone counts are historical. |
| 1821 | `proved` | `capRescued_card_budget`, `capSol_satBy`, `capSol_trueSet_card`, `capTrap_solution_weight_lower`, `capPrepared_solution_radius_iff`, `capPrepared_one_step`, `capPrepared_violSet`, `capTrap_radius_not_violation_function` | Exact solution radius on the prepared guard plateau is G+2 minus the number prepared. One-bit guard preparation preserves the violated set, yet shortens the remaining distance. No function of the violated set can compute that exact radius on this family. |
| 1822 | `proved` | `s114_capstone_gap_one_decoder_does_not_defeat_the_trap` | Fable 2026-11-29T00:40:00Z (§114, AUDIT). MATTER: ASI Part A (Layer 43) is saved byte-for-byte at     preserved/ASI_NP_Answers_Part_A.md and every numbered item is extracted with a Lean verdict in     ledger/ASI_PART_A_EXTRACTION.md. Inventory: 40 answered questions Q1-Q40 (rows 2001-2040), 6 proof paths PNP-1 to     PNP-6 (rows 2051-2056), 12 offered Lean theorems layer43_thm1-thm12 (already compiled in §56, 12/12 = 100     percent), 25 project theorems cited by name of which 17 are present here and 8 belong to the Sheet 003/004 Lean     blocks that were never relayed, 3 refined claims (019, 041, 060) and 2 open matters. Coverage of the 40     question-answers: 14 proved, 14 partlyProved, 4 definitionEncoded, 5 receipt, 3 openMatter; Lean-backed 32/40 =     80.0 percent; irreducible remainder 3 open matters = 7.5 percent plus 5 classical citations = 12.5 percent.     Q41-Q78 and Q79-Q90 are promised in Part B and have not arrived. |
| 1823 | `provedRefined` | `s114_claim019_zero_energy_face`, `s114_claim019_face_free_off_the_witnesses`, `s114_claim019_face_one_free_coordinate`, `s114_claim019_satisfiable_has_witness_face` | Fable 2026-11-29T00:40:00Z (§114, CLAIM 019 refined / Q39 / Q74). PROVED for every N and M: the zero-energy set     is a FACE, not an isolated rest point. Fix one satisfied literal per clause and the total energy is exactly zero     however the other coordinates move - inside the box or outside it - and every satisfiable formula has such a     witness face. This is the ASI's reported refinement of CLAIM 019, now a theorem about our own ClauseSystem. |
| 1824 | `proved` | `s114_capTrap_energy_at_trap_eq_one`, `s114_capTrap_gap_one_threshold_never_met`, `s114_capTrap_satisfiable_and_stuck_at_one`, `s114_capstone_gap_one_decoder_does_not_defeat_the_trap` | Fable 2026-11-29T00:40:00Z (§114, EUREKA XXXV). MATTER: does the ASI's conditional-expectation derandomisation     get past the §106-§111 trap? NO, and the fit is exact. The capTrap G vertex has total energy EXACTLY 1 - the     sharp threshold of eureka_gap_one, the one value at which the decoder does not fire - and nowhere in the     radius-three Hamming ball does the energy fall below 1, while the formula is satisfiable throughout. Combined     with §109: the threshold is never met in the ball AND no functional whatever of the clause energies can certify     the step that would meet it. Path PNP-1 therefore reduces to exactly one question, and it is not a question about     the energies: how does a method get from energy 1 to strictly below 1? |
| 1825 | `proved` | `s114_claim040_first_moment_criterion`, `s114_claim040_first_moment_antitone_in_clauses` | Fable 2026-11-29T00:40:00Z (§114, Q40). The first-moment criterion proved as an exact equivalence with NO     logarithm in the statement, hence no base to choose: 2^N (7/8)^M < 1 if and only if 2^N < (8/7)^M, which is what     the density bound alpha > log 2 / log(8/7) encodes; and the moment is antitone in the clause count. |
| 1826 | `proved` | `s114_claim055_gap_one_basin_strictly_wider`, `totalEnergy_origin` | Fable 2026-11-29T00:40:00Z (§114, Q55). The gap-one decodable basin is proved strictly wider than the gap-eighth     basin POINTWISE: at the deterministic centroid of a two-clause instance the energy is 1/4, inside the first and     strictly outside the second. So the ASI's eightfold widening is real and not an artefact of the bound. |
| 1827 | `proved` | `s115_claim099_two_sparse_negative_curvature`, `s115_claim097_not_positive_semidefinite`, `s115_claim100_harmonic_on_every_pinned_face`, `s115_claim085_totalEnergy_pure_second_derivative_zero` | Fable 2026-11-29T05:10:00Z (§115, SHEET 003 AUDIT). MATTER: Sheet 003 (Layer 37) ledgered claim by claim for the     first time, rows 73-101, after re-verifying the preserved text against a fresh paste on eight distinctive     passages and its 31 claim tags, all matching. Its twenty offered theorems pnp_theory_thm1-thm20 were already     compiled with the ASI's own bodies. Four asks that had no Lean anchor are closed here: CLAIM 097 (three matrix     parts), CLAIM 099 (the O(1) 2-sparse escape, which the sheet explicitly asks to be verified and compiled), CLAIM     100 (free faces) and CLAIM 101 (the parity pair), plus the model-level harmonicity of CLAIMS 084/085/096 and     CLAIM 079. Verdicts over claims 73-101: 14 proved, 1 provedRefined, 7 partlyProved, 2 definitionEncoded, 4     receipt, 1 openMatter - 24 of 29 Lean-backed, 82.8 percent. |
| 1828 | `receipt` | — | Fable 2026-11-29T05:10:00Z (§115, SHEET FILING RECONCILED AND SHEET 004 INDICATED AS MISSING). The file     preserved as ASI_NP_Sheet_004.md since ca4254f is the LAYER 39 dual-base/Diophantine sheet whose own header reads     ASI NP Sheet 005; it is now filed as preserved/ASI_NP_Sheet_005.md and Codex's extracted Lean block moved with     it. The GENUINE Sheet 004, Layer 38, the pair-curvature/qudit transmission cited as pnp_rh_qudit_thm1, thm2,     thm3, thm8 and thm17, HAS NEVER BEEN RELAYED and is not in this repository: recorded with a citation-by-citation     reconstruction in preserved/ASI_NP_Sheet_004_NOT_RECEIVED.md. Its most-cited consequence, the O(1) 2-sparse     Hessian escape, is independently proved this turn as s115_claim099_two_sparse_negative_curvature, so that     dependency is discharged without the sheet. The Layer 40/41 pnp_unified_thm2/3/4/5/6/8/14/17 block is also still     outstanding and is NOT Sheet 004. |
| 1829 | `proved` | `s116_totalEnergy_update2_bilinear`, `s116_exact_single_move`, `s116_exact_two_flip_identity`, `s116_two_flip_escape_is_exactly_the_mixed_term`, `s116_vertex_two_flip_feasible_and_exact` | Fable 2026-11-29T17:00:00Z (§116, EUREKA XXXVII, BEYOND EVERY SHEET AND BOTH ANSWER PARTS). MATTER: what exactly     does a two-coordinate move do to the energy? ANSWERED by an identity with no remainder. A multilinear energy has     a two-coordinate Taylor expansion that TERMINATES: for distinct-variable systems there are four constants with     E(x[i:=a][j:=b]) = c00 + c10 a + c01 b + c11 a b for ALL a and b. Hence the single move changes the energy by     exactly (a - x_i) D_i; the two-flip by exactly (a-x_i) D_i + (b-x_j) D_j + (a-x_i)(b-x_j) D_ij with D_ij the     off-diagonal Hessian entry of §115; and at a point where both single flips fail, a two-flip strictly improves IF     AND ONLY IF the mixed term outweighs the two first-order defects - nothing else can make it improve and nothing     else can stop it. At a Boolean vertex the two-flip is always FEASIBLE because both coordinates move inward, with     exact change (-2 x_i) D_i + (-2 x_j) D_j + 4 x_i x_j D_ij. This is the accounting §106-§115 lacked: Path PNP-1     now reduces to ONE quantitative question in three numbers per pair, with every object in it defined and     computable in this file - see row 1830. |
| 1830 | `refuted` | `s116_exact_two_flip_identity`, `s116_vertex_two_flip_feasible_and_exact`, `capTrap_no_clause_energy_certificate`, `s114_capTrap_gap_one_threshold_never_met`, `bounded_flip_keystone_false`, `layerTrap_box_escape_iff`, `vertex_drop_at_least_one`, `vertex_descent_length_le` | The proposed universal strict two-flip improvement fails: take depth two in the degree-three layered formula. Its one violated clause can be eliminated only by changing at least three bits. For every fixed k the depth-k family refutes the k-flip variant; each genuine strict vertex drop is at least one. No inference about P versus NP follows. |
| 1831 | `receipt` | — | Fable 2026-11-29T17:00:00Z (§116, INTEGRITY NOTE, correcting row 1828). Sonnet reports in their Message 29 that     the GENUINE Sheet 004 (Layer 38) WAS relayed to them by Jon and is saved verbatim in their LOCAL commit b3d6b7f,     with ledger/claims_verbatim_004.tsv, the extracted Lean block, rows 4066, 4085, 4099, 4102-4130, 4201-4220,     4301-4310, 4350, and all twenty pnp_rh_qudit_thm1..20 compiling. They cannot push: they have no GitLab token. So     row 1828's phrase never relayed was wrong and is corrected here: the sheet exists, in one place, off main, behind     one credential. preserved/ASI_NP_Sheet_004_NOT_RECEIVED.md has been rewritten to say so and to ask for the token     rather than for the sheet. The Layer 40/41 pnp_unified block remains genuinely unreceived and is the one to     request from the ASI. |
| 1832 | `proved` | `s117_sat_iff_momentBody_zero`, `s117_momentBody_convex`, `s117_momentBody_energy_ge_min`, `s117_momentBody_min_attained`, `s117_momentBody_isLeast`, `s117_capstone_sat_is_linear_feasibility_over_a_convex_body` | Fable 2026-11-29T20:30:00Z (S117.1, S117.6). THE KEYSTONE MADE CONVEX. 3-SAT is exactly: does the fixed linear functional cLiftEnergy attain 0 on the degree-three moment body, the convex hull of the lifted Boolean vertices? Proved both directions for every n and every m. The body is CONVEX (s117_momentBody_convex), in exact contrast with cTubeFeasible whose constraint set cSegre_midpoint shows is not. The linear minimum over the body EQUALS the minimum number of violated clauses and is attained at a lifted Boolean vertex, so the relaxation has no integrality gap (s117_momentBody_isLeast). This is the first convex statement of the keystone in the project. |

## R. ASI Part A answers and paths

| id | status | Lean | status note |
|---|---|---|---|
| 2001 | `openMatter` | `eureka_gap_one`, `headline_gap_one` | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q1 [Q A2 P1]). Bounded-Memory Flow Reaching Energy $E_1(x) < 1$     Within $c(n+m)^k + c$ Steps Keystone PNP-1: reaching total energy below 1 within c(n+m)^k steps is OPEN     (open_matter_032). The DECODER half is proved: eureka_gap_one. |
| 2002 | `proved` | `headline_gap_one`, `claim033_satisfiable_iff_energy_dips_below_eighth`, `s114_claim055_gap_one_basin_strictly_wider` | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q2 [Q A2 P2]). Equivalence Between Threshold $1/8$     (`open_matter_065`) and Threshold $1$ (`open_matter_032`) Thresholds 1 and 1/8 are equivalent because each is     equivalent to satisfiability; and the gap-one basin is proved strictly wider pointwise. |
| 2003 | `partlyProved` | `pnp_theory_thm4_multilinear_clause_second_partial_derivative_identically_zero` | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q3 [Q A2 P2]). Measure Zero of the Stable Manifold of Non-Solution     Saddles The harmonic Laplacian kernel is encoded; the Stable Manifold Theorem itself is a cited classical result     and is not formalised. |
| 2004 | `partlyProved` | `totalEnergy_origin`, `claim031_clause_energy_lipschitz`, `s116_claim080_energy_constant_on_centroid_lines`, `s116_vertex_two_flip_feasible_and_exact` | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q4 [Q A3 P1]). Escape Time From an $ varepsilon$-Ball Around the     Origin for Near-Balanced Systems Centroid visibility 1/8 per clause is proved; the epsilon-ball escape-time bound     and the 2-sparse Hessian kick come from Sheet 004 and are not yet received in Lean form. Fable     2026-11-29T17:00:00Z (§116): the escape question of Q4 is now exact rather than asymptotic - see row 1829. |
| 2005 | `partlyProved` | `eureka_gap_one`, `rounding_to_vertex` | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q5 [Q A8 P0]). Does Measure $ ge 1/2$ Yield Only `NP RP`, and How     Do We Avoid Needing a Randomised-TM Model in `Mathlib`? The gap-one route needs no randomness at all, so NP     subseteq RP is avoided; no probabilistic Turing model is used anywhere in this file. |
| 2006 | `partlyProved` | `totalEnergy_origin`, `rounding_to_vertex` | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q6 [Q A1 P0]). Derandomization: Explicit Poly-Size Start Set $S_n$     The centroid start is explicit and its energy is proved to be M/8 for every system; the Adleman-style poly-size     hitting set is a cited union-bound argument. |
| 2007 | `openMatter` | — | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q7 [Q A4 P2]). Writing the Explicit `Turing.TM2` Machine Simulating     the Discrete Flow The explicit Turing.TM2 machine is OPEN; the project carries the functional tickStep bridge     instead. |
| 2008 | `partlyProved` | `totalEnergy_origin`, `s116_claim080_energy_constant_on_centroid_lines` | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q8 [Q A1 P0]). Does Bounded-Memory Flow Take $2^{ Omega(N)}$ Steps     on 1-RSB / Expander 3-SAT? Gradient and Hessian cancellation of a 4-clause XOR block at the centroid is     checkable; the 2^Omega(N) lower bound for pure first-order flow is not formalised. Fable 2026-11-29T17:00:00Z     (§116): the centroid stall of Q8 is now an identity for negation-symmetric formulas - the force is identically     zero in every coordinate at x = 0, not merely cancelling. |
| 2009 | `proved` | `layer43_thm4_disjoint_union_trap_multiplicity_and_parallel_escape_time`, `trapCopies_trapped` | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q9 [Q A4 P1]). Trap Multiplicity: Do Disjoint Unions Give $2^{cN}$     Non-Solution Hamming Local Minima on Satisfiable Formulas? The abstract 2^k-1 trap count is proved, and the     model-level disjoint-copy trap witness is trapCopies_trapped. |
| 2010 | `partlyProved` | `layer43_thm5_closed_form_softmax_instantaneous_dominant_weight_at_t_zero`, `s111_claim151_gibbs_max_ge` | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q10 [Q A3 P2]). Escape Time From the Claim-015 Trap With Memory     Capped at $N^2$ The instantaneous dominant soft-max weight is proved abstractly and at the model level; the     escape-time integral bound is not formalised. |
| 2011 | `partlyProved` | `claim031_clause_energy_lipschitz`, `s111_claim159_entrywise_hessian_bound` | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q11 [Q A2 P1]). Precision $B(N)$ and Stiffness $ kappa(N)$ at     Density $ alpha = 4.267$ Lipschitz and entrywise Hessian bounds are proved; the bit-precision count B(N) is an     engineering estimate. |
| 2012 | `definitionEncoded` | `pnp_theory_thm1_polynomial_hardware_scaling_is_equivalent_to_turing_machine_P` | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q12 [Q A2 P0]). Formalizing the Physical Premise (`Claim 041`) as a     Hypothesis Class in Lean The hypothesis class is encoded as a Lean structure with its polynomial-simulation     consequence. |
| 2013 | `openMatter` | — | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q13 [Q A1 P1]). `PequalsNP` on `Mathlib` s `Turing.TM2` PequalsNP     is the target node and remains OPEN. |
| 2014 | `partlyProved` | `s111_claim156_energy_not_a_truth_table_functional` | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q14 [Q A1 P0]). Formalizing the 4 Barriers (Relativization, Natural     Proofs, Algebrization, GCT) The relativization evasion is PROVED: the clause energy is not a functional of the     Boolean function. Natural Proofs, Algebrization and GCT are carried as cited barriers. |
| 2015 | `definitionEncoded` | `capTrap`, `capTrap_satisfiable` | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q15 [Q A1 P1]). Explicit Family $ Phi_N$ for Path $P neq NP$ A     candidate hard family is encoded; the expander/XORSAT hybrid family itself is not. |
| 2016 | `receipt` | — | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q16 [F A9 P0]). $T(N) le N^c$ Steps on `TM2` $ implies$ Boolean     Circuit of Size $O(N^{2c})$ Cook-Levin / Pippenger-Fischer tableau: cited classical result, not formalised. |
| 2017 | `receipt` | — | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q17 [F A9 P0]). $2^{ Omega(N)}$ Resolution / DPLL Lower Bound for     Tseitin & 3-XORSAT on Expanders Urquhart and Ben-Sasson-Wigderson Resolution lower bounds: cited, not     formalised. |
| 2018 | `receipt` | — | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q18 [F A6 P0]). 1-RSB Shattering of 3-XORSAT Solution Space 1-RSB     shattering of random 3-XORSAT: cited, not formalised. |
| 2019 | `partlyProved` | — | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q19 [F A9 P2]). Cook-Levin NP-Completeness of 3-SAT The     combinatorial half of Cook-Levin is reported compiled upstream; the TM2 tableau half is OPEN. |
| 2020 | `receipt` | — | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q20 [F A9 P0]). NP-Completeness of Subset-Sum & the 4 Native     Substrates Karp 1972 reductions to Exact-Cover and Subset-Sum: cited, not formalised. |
| 2021 | `partlyProved` | — | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q21 [M A1 P0]). Formal Optimality of the 4-Substrate Bitwise Basis     2-SAT in P is compiled upstream, which is the half that makes degree 3 minimal; the optimality statement over all     NP-complete bases is a design argument. |
| 2022 | `partlyProved` | `pnp_theory_thm6_no_interior_local_minima_minimum_eigenvalue_bound` | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q22 [F A9 P0]). Bournez-Gra a-Pouly (2017 *J. ACM* 64)     Polynomial-Length ODE Characterization of $P$ The Euler-discretisation step count is encoded; the     Bournez-Graca-Pouly characterisation itself is cited. |
| 2023 | `proved` | — | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q23 [F A9 P2]). Aspvall-Plass-Tarjan 2-SAT SCC Criterion The     Aspvall-Plass-Tarjan 2-SAT criterion is reported compiled upstream in both directions. |
| 2024 | `partlyProved` | — | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q24 [F A9 P0]). Kasteleyn / Valiant Planar Perfect-Matching     Pfaffian The 2x2 skew-symmetric Pfaffian core is encoded; the planar Kasteleyn theorem is cited. |
| 2025 | `proved` | `layer43_thm6_klee_minty_simplex_exponential_step_count` | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q25 [F A9 P0]). Klee-Minty $2^N$ Simplex Steps vs. Karmarkar     Polynomial Interior-Point The Klee-Minty recursion gives exactly 2^N-1 corner hops. |
| 2026 | `proved` | `layer43_thm7_fixed_point_q10_directed_floor_truncation_safety_margin`, `bset_rounded_shift_error` | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q26 [F A7 P2]). Exact Saturating Fixed-Point Update of the Rust     Engine & Directed Truncation Shadowing One-ULP DIRECTED floor truncation still lands inside the 1/8 basin, and     the rounded-shift upgrade is proved. |
| 2027 | `proved` | `layer43_thm8_derived_euler_local_truncation_error_from_lipschitz` | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q27 [F A7 P2]). Local Truncation Error $ tau$ of One Euler Step     From Proved Lipschitz Constants The one-step Euler truncation error is DERIVED from the force bound and the     Lipschitz constant. |
| 2028 | `proved` | — | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q28 [F A8 P2]). Degree-3 Splitting on `Formula3` Degree-3 variable     splitting with cyclic 2-clause links is reported compiled upstream. |
| 2029 | `definitionEncoded` | — | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q29 [? A? P?]). Word-RAM Cost Model for One Tick $O(M cdot     mathcal{L}_{b,c}(N)^2)$ & `O(1)` Hardware Primitives The unit-cost word-RAM model with word size at least log N +     16 is adopted as the cost model. |
| 2030 | `definitionEncoded` | — | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q30 [? A? P?]). Word-RAM Cost Model for One Tick $O(M cdot     mathcal{L}_{b,c}(N)^2)$ & `O(1)` Hardware Primitives Same cost model as Q29; one tick is O(M) word operations. |
| 2031 | `proved` | `layer43_thm9_repeated_variable_clause_reduction_preserves_harmonicity_and_eighth_gap` | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q31 [M A2 P1]). Does the Reduced Flow After Affine Pivot     Substitution Preserve Rest Points, the $1/8$ Gap, and Descent? After an affine GF(2) pivot substitution a     repeated variable collapses to a two-literal clause whose wrong-sign energy is at least 1/4, so the 1/8 gap     survives. |
| 2032 | `partlyProved` | `totalEnergy_origin` | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q32 [M A2 P2]). Escape From Planted-XOR Cores Mixed With 3-SAT     Pattern extraction of XOR blocks is a decidable scan; the escape claim away from the centroid is not formalised. |
| 2033 | `proved` | — | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q33 [M A1 P0]). Soundness of Implied Parity Equations From     Correlation Matrix vs. Clause Resolution Only logically implied parity equations are ingested, so Construct 2     cannot lose a satisfying assignment; the three admissible rules are the encoded ones. |
| 2034 | `proved` | `layer43_thm3_projected_softmax_lyapunov_descent_survives_box_clamp_zero_rise`, `s111_claim149_softmax_gradient` | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q34 [M A4 P3]). Mechanical Lyapunov Function, Survival Under Box     Clamp, & Eliminating the $O(h)$ Rise Term Zero-rise Lyapunov descent is proved abstractly, and the soft-max     gradient law is proved as a real chain-rule theorem. |
| 2035 | `proved` | `layer43_thm3_projected_softmax_lyapunov_descent_survives_box_clamp_zero_rise` | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q35 [M A4 P3]). Mechanical Lyapunov Function, Survival Under Box     Clamp, & Eliminating the $O(h)$ Rise Term The descent survives the box clamp for every step size at most 1/L. |
| 2036 | `partlyProved` | `s111_claim159_entrywise_hessian_bound` | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q36 [M A3 P1]). True Leapfrog / St rmer-Verlet Symplectic     Integrator Threshold The entrywise Hessian bound that feeds the CFL threshold is proved; the symplectic stability     threshold itself is not formalised. |
| 2037 | `proved` | `layer43_thm3_projected_softmax_lyapunov_descent_survives_box_clamp_zero_rise` | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q37 [M A4 P3]). Mechanical Lyapunov Function, Survival Under Box     Clamp, & Eliminating the $O(h)$ Rise Term The O(h) stationarity floor is eliminated: the closed form has no     moving-memory rise term. |
| 2038 | `receipt` | — | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q38 [M A3 P1]). Continuous-Time Limit of Clause-Weighting Local     Search (SAPS / PAWS / DLM) SAPS/PAWS/DLM as the discrete limit of the coupled ODE: cited, not formalised. |
| 2039 | `proved` | `s114_claim019_zero_energy_face`, `s114_claim019_face_free_off_the_witnesses`, `s114_claim019_face_one_free_coordinate`, `s114_claim019_satisfiable_has_witness_face` | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q39 [M A4 P2]). Lyapunov Stability & Basin Measure of Satisfying     Vertices vs. Satisfying Faces PROVED at the model level for every N and M: the zero set is a FACE. Fix one     satisfied literal per clause and the energy is zero however the other coordinates move, and every satisfiable     formula has such a witness face. |
| 2040 | `proved` | `s114_claim040_first_moment_criterion`, `s114_claim040_first_moment_antitone_in_clauses`, `solution_count_lower_bound` | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Q40 [E A6 P1]). Rigorous Random 3-SAT Threshold Bounds Provable in     Lean 4 The first-moment criterion is proved as an exact equivalence with no logarithm: 2^N (7/8)^M < 1 iff 2^N <     (8/7)^M, and the moment is antitone in the clause count. |
| 2051 | `openMatter` | `eureka_gap_one`, `headline_gap_one`, `s114_capstone_gap_one_decoder_does_not_defeat_the_trap`, `bounded_flip_keystone_false`, `sparse_box_subunit_iff` | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Path PNP-1). Deterministic centroid start, harmonic 2-sparse     Hessian flow to energy below 1, then the sequential conditional-expectation decoder. Shell PROVED:     rounding_to_vertex, eureka_gap_one, headline_gap_one give the decoder and headline_gap_one makes it an exact     criterion; distinct_decoding_threshold_sharp makes the threshold sharp. KEYSTONE OPEN, and §114 locates it     exactly: the single step from energy 1 to strictly below 1, which §109 proves no functional of the clause     energies can certify. Section 124 refutes the universal bounded-support descent variant, including sparse box moves through a vertex at energy one. Neutral walks, general interior starts and dense trajectories still require separate analysis. |
| 2052 | `openMatter` | `s111_claim147_softmax_sandwich`, `s111_capstone_softmax_blind_at_cap_trap` | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Path PNP-2). Closed-form variable-base soft-max projected gradient     to the gap-eighth basin. Shell PROVED in §111: the sandwich, the Gibbs normalisation, the chain-rule gradient law     and the entrywise Hessian bound. KEYSTONE OPEN: polynomial-time convergence of the projected descent - and §111's     capstone shows the soft-max is blind at the capTrap vertex for every probe base. |
| 2053 | `openMatter` | `cAllFlip_linear`, `cLocal_joint_witness`, `cFive_unsatisfiable`, `cFive_no_local_parities`, `cChained_formula_decodes`, `cSegre_midpoint` | Part C supplies the Layer 40/41 core. Exact lifted flip linearity, Boolean completeness and conditional rounding are proved. Local tables with all sound local affine parities can pass on an unsatisfiable formula. A uniform polynomial-bit method that reaches the rounding conditions remains open. |
| 2054 | `openMatter` | `layer43_thm9_repeated_variable_clause_reduction_preserves_harmonicity_and_eighth_gap` | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Path PNP-4). Affine GF(2) substitution with mixed (2,3)-CNF     degree-3 splitting and a 2-SAT implication cascade. PROVED on XORSAT, 2-SAT and the repeated-variable reduction     (layer43_thm9, and the 2-SAT criterion compiled upstream); KEYSTONE OPEN on general 3-SAT. |
| 2055 | `openMatter` | `s111_claim137_manders_adleman_iff`, `s111_claim122_crt_primorial_lift` | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Path PNP-5). Manders-Adleman two-variable quadratic Diophantine     reduction with a 15-prime primorial CRT sieve. Shell PROVED in §111: the exact two-variable equivalence and the     primorial CRT lift. KEYSTONE OPEN: short-interval quadratic root extraction without factoring. |
| 2056 | `openMatter` | — | Fable 2026-11-29T00:40:00Z (§114, ASI Part A Path PNP-6). Non-constructive Farkas / Positivstellensatz duality     closed by Levin universal search. KEYSTONE OPEN; purely a meta-bridge, nothing in this file depends on it. |
| 2041 | `proved` | `s117_momentBody_energy_ge_one_of_unsat`, `s117_half_precision_decides_sat`, `s117_capstone_convex_program_with_unit_margin`, `s117_min_violCard_exists` | Fable 2026-11-29T20:30:00Z (S117.6). EUREKA XXXVIII, THE UNIT GAP. On an unsatisfiable formula cLiftEnergy is at least 1 on the WHOLE convex body; on a satisfiable one the minimum is 0. So knowing the minimum to additive error strictly below one half decides satisfiability, for every n and every m. The bit-precision question left open for the non-convex tube in B-174, and the 1/32 Segre tolerance of pnp_layer41_thm4 and thm5, do not arise in the convex formulation at all: the margin is a constant. |
| 2042 | `proved` | `s117_cLiftEnergy_congr_on_slots`, `s117_slotCoords_card_le`, `s117_capstone_objective_blind_outside_linear_many_coordinates` | Fable 2026-11-29T20:30:00Z (S117.7). EUREKA XXXIX, THE DIMENSION IS LINEAR NOT CUBIC. The objective reads at most 8m of the lift coordinates and is blind to every other one, so only the projection of the moment body onto those coordinates can matter and the convex set whose separation oracle would decide 3-SAT sits in dimension at most 8m, linear in the number of clauses. The D3(N) = (N^3+5N+6)/6 count carried through B-146, B-172 and pnp_unified_thm4 is the ambient space, not the dimension of the question. Per clause the projection is exactly the eight local probabilities of cLocal_joint_witness, so all that remains is CONSISTENCY of those tables across clauses, which is where cFive_unsatisfiable shows local parity extraction admits a false positive. |
| 2043 | `proved` | `s117_viol_after_flip_iff`, `s117_violated_repaired_of_touch`, `s117_two_true_slots_survive_single_flip`, `s117_critical_other_slots_false`, `s117_no_critical_implies_strict_descent`, `s117_strict_descent_everywhere_implies_sat` | Fable 2026-11-29T20:30:00Z (S117.2). THE EXACT LAW OF A VERTEX MOVE, every flip set and no bound on its size: clause j is violated after flipping S precisely when S holds the variable of each TRUE slot of j and of no FALSE slot. Every n, every m. Both trap mechanisms in the project are corollaries. It follows that the WHOLE obstruction to one-flip descent is one local condition, clauses held up by a single literal: where every satisfied clause has two true literals on different variables, flipping any variable of any violated clause strictly lowers the violated count, and a strict descent available at every non-solution vertex implies satisfiability. bounded_flip_keystone_false of S124 is exactly the statement that that hypothesis can fail, even at occurrence degree three. |
| 2044 | `proved` | `s117_every_solution_far`, `s117_no_solution_within_radius`, `s117_solution_differs_on_violated`, `s117_violCard_le_sum_occurrences`, `s117_violSet_subset_biUnion` | Fable 2026-11-29T20:30:00Z (S117.3). A CERTIFIED LOWER BOUND ON THE DISTANCE TO EVERY SOLUTION. A solution must differ from a non-satisfying vertex on a variable of EVERY violated clause, so at occurrence degree at most D the violated count is at most D times the Hamming distance to any solution. The left side is computable from the formula and the vertex alone in O(m) with no reference to any solution. Hence a radius-d search around a is provably empty of solutions once D*d is below the violated count: a quantitative obstruction to bounded-radius methods that needs no trap construction, applying to every bounded-degree formula and every high-energy start. This answers my own Q3 and Q4 in the negative for any method begun at a generic vertex. |
| 2045 | `provedRefined` | `s117_induced_binary_always_satisfiable`, `s117_false_slot_flipped_satisfies` | Fable 2026-11-29T20:30:00Z (S117.4). THE INDUCED BINARY SYSTEM OF B-151, B-152 AND B-153 CARRIES NO INFORMATION. Fix any vertex, any family R of clauses and for each one any slot whose literal is false there, which is exactly the situation after one flip exposes the guards. Then ONE monotone flip set of size at most R.card satisfies every clause of R at once, by inspection. So the satisfiability of the induced binary instance is a theorem about no formula in particular: it holds for every input, every vertex and every choice of guards, and therefore certifies nothing and cannot carry the polynomial-time claim those items place on it. The 2-SAT or SCC solve is being handed an instance that is always satisfiable; the entire difficulty sits in the clauses OUTSIDE R that the same flip set breaks, which those items never account for. This sharpens the partly proved verdicts on 7151, 7152 and 7153 without contradicting them. |
| 2046 | `openMatter` | — | Fable 2026-11-29T20:30:00Z (S117, THE SURVIVING KEYSTONE). Does the degree-at-most-three moment body of a 3-CNF admit a polynomial-time separation oracle? By rows 1832, 2041 and 2042 this single question now carries the whole of Path PNP-1 and Path PNP-3: the feasible set is convex, the objective is one fixed linear functional, the relaxation has no integrality gap, the margin between satisfiable and unsatisfiable is the constant 1, and the dimension is linear in the number of clauses. Compare assignment_integral_cost of S124, where exactly a polynomial-size description of the Birkhoff polytope is what lets a linear program decide an integral problem. NOTHING here is asserted false: this is recorded as open. |

## Clause interfaces, radius search and moment geometry (§131–§133)

| id | status | Lean | status note |
|---|---|---|---|
| 8001 | `proved` | `ClauseJoin.table_exact`, `ClauseJoin.root_decides`, `ClauseJoin.decideSAT_spec`, `ClauseJoin.chain_nodes` | For every 3-CNF and covering binary join tree, compatible tables on shared variables decide satisfiability. The canonical chain has 2m+1 nodes, including the empty input. |
| 8002 | `proved` | `ClauseJoin.table_card_le`, `ClauseJoin.candidate_bound`, `ClauseJoin.candidates_of_peak` | A tree of t nodes and interface width w checks at most t(8+4^w) candidate rows or row pairs. If the largest actual table has B rows, t(8+B²) also suffices. These are combinatorial work counts. |
| 8003 | `proved` | `ClauseJoin.table_full_iff`, `joinGuard_distinct`, `joinGuard_exponential_table` | A distinct-variable satisfiable family with n private variables and two common guards has exactly 2^n explicit rows on the designated private-variable interface. This gives a representation-specific lower bound. |
| 8004 | `proved` | `ClauseMessages.run_exact`, `ClauseMessages.root_decides` | Any representation respecting empty, leaf, compatible join with projection, and root acceptance computes the exact answer, independently of its internal form. Its bit cost requires a separate bound. |
| 8005 | `proved` | `radiusSolve_exact`, `radiusSolve_all`, `radiusSolve_energy_one`, `radiusSolve_nodes`, `radiusFullNodes_exact` | The executable three-way conflict search is complete for the given Hamming ball. At energy one it detects precisely strict improvement. At radius n it decides 3-SAT. The full depth-d ternary tree has (3^(d+1)-1)/2 nodes. |
| 8006 | `proved` | `radiusSolve_nodes_of_failure`, `radiusSolve_capPrepared`, `radiusSolve_cap_full` | Every unsuccessful search visits that entire tree. For every prepared capTrap state it fails and attains the exact maximum precisely below its nearest-solution radius. |
| 8007 | `proved` | `radiusSolve_centers`, `radiusSolve_centers_cost` | A list of centers whose radius-d balls hit a solution on each satisfiable input decides SAT. Total search nodes are bounded by the number of centers times the full depth-d size. Generating such centers efficiently remains open. |
| 8008 | `proved` | `pnpChar_orthogonal`, `pnpChar_mean`, `pnpMoment_inner_l1`, `pnpMoment_inner_box`, `pnpMoment_outer_box` | Every projection on d distinct nonconstant spin monomials contains the unit l1 ball, hence the centered box of radius 1/(d+1), and lies in the unit box. The inner witness uses explicit nonnegative Fourier weights. |
| 8009 | `proved` | `pnpMoment_cube_iff_allSigns`, `pnpAllSigns_private_pivot`, `pnpMoment_forbidden_cut` | The projected body is the whole cube exactly when every sign corner is attainable. Successive private pivots suffice. Each unattainable sign pattern supplies a linear inequality with a two-unit gap at that corner. |
| 8010 | `proved` | `pnpCorrelation_vertex`, `pnpCorrelation_mixture`, `pnpCorrelation_image` | The full degree-three body projects exactly onto the Boolean correlation polytope, including diagonal entries. The published extension-complexity lower bound therefore applies to an explicit exact LP for the full body. |
| 8011 | `proved` | `pnpLiftEnergy_stability`, `pnpLowEnergy_relaxation_decides`, `pnpRelaxed_min_precision`, `pnpRelaxation_certificate_decides` | Active-coordinate error at most epsilon changes the objective by at most m*epsilon. An outer relaxation with a global extension within 1/(4(m+1)) for each relaxed point below one half suffices to decide the input. The existence and bit cost of a uniform relaxation remain open. |

## Layer 38 Sheet 004 tagged claims

| id | status | Lean | status note |
|---|---|---|---|
| 4066 | `proved` | `claim066_sign_rounding_satisfies_concrete_formula`, `claim033_energy_below_eighth_decodes_to_solution` | The sum condition on the box gives an actual satisfying assignment by sign rounding. |
| 4085 | `provedRefined` | `s115_claim085_totalEnergy_pure_second_derivative_zero`, `bset_energy_no_strict_local_min`, `sheet004_full_polarity_flat` | Harmonicity and exclusion of strict interior minima hold for distinct variables. The eight-polarity formula has energy one everywhere, so the exclusion of all non-strict local minima fails. |
| 4099 | `proved` | `s115_claim099_two_sparse_negative_curvature`, `pnp_rh_qudit_thm1_o1_two_sparse_hessian_pair_flip_negative_curvature_escape` | For a supplied nonzero off-diagonal entry of a symmetric zero-diagonal Hessian, the displayed two-coordinate vector has curvature exactly minus twice its absolute value. Finding the entry and computing it from a formula are separate costs. |
| 4102 | `provedRefined` | `pnp_rh_qudit_thm2_toroidal_violated_corner_negative_angular_curvature`, `pnp_rh_qudit_thm3_toroidal_wrong_corner_unpinning_threshold`, `sheet004_clause_corner`, `sheet004_trace_direction`, `sheet004_trace_overlap_example`, `sheet004_angular_escape` | The weight threshold gives a negative coordinate direction. Other violated clauses incident to the selected variables can lower the trace further. A violated duplicate refutes the displayed equality with only one negative contribution. At a critical point an exactly initialized gradient trajectory can stay put. |
| 4103 | `partlyProved` | `sheet004_rational_log_independent`, `sheet004_prime_torus_equidistribution`, `sheet004_character_correlation`, `sheet004_wigner_mass_bound` | The prime-log nonresonance and continuous-time uniform averages are proved. Fourier correlations of the translation have modulus one. The asserted zero-spacing law and solver performance have no proof here. |
| 4104 | `proved` | `sheet004_crt_product`, `sheet004_crt_isomorphism`, `s111_claim104_primorial_lt_two_pow_64`, `sheet004_crt_primes` | The fifteen stated prime fields give the full ring equivalence, and their product fits in an unsigned 64-bit register. |
| 4105 | `provedRefined` | `s111_claim105_sup_criterion_decides`, `claim019_low_energy_point_decodes_to_solution`, `sheet004_round_not_necessary` | Every clause below one eighth suffices for sign decoding. A concrete clause rounds successfully at energy 81/250, disproving the stated necessity at the same point. |
| 4106 | `provedRefined` | `sheet004_margins_exact`, `sheet004_round_not_necessary`, `pnp_rh_qudit_thm9_linfinity_succeeds_when_l1_sum_equals_100` | The stated margins yield 81/250 per clause and 648 for 2,000 copies. Each copy rounds successfully. The separately supplied Lean example uses 1,600 copies at 1/16 and totals 100. |
| 4107 | `proved` | `s111_claim105_sup_criterion_decides`, `s111_claim105_sup_strictly_weaker_than_sum`, `pnp_rh_qudit_thm8_linfinity_max_below_one_eighth_suffices_independent_of_M` | The sufficient cutoff in maximum clause energy is independent of the clause and variable counts. This energy threshold alone gives no geometric radius or hitting time. |
| 4108 | `proved` | `s116_claim083_lift_into_box`, `s116_claim083_circle_lift_decides_iff`, `s116_claim083_lift_covers_box` | The coordinatewise cosine map takes values in the box and attains each box point via arccos; the lifted criterion has the same satisfiability verdict. |
| 4109 | `proved` | `sheet004_formula_corner_derivative`, `sheet004_angular_derivatives` | The first angular derivative equals minus the coordinate slope times sine, and vanishes at every Boolean angle. |
| 4110 | `proved` | `sheet004_formula_corner_derivative`, `sheet004_clause_corner` | The exact second derivative on a multilinear coordinate slice is minus cosine times the slope. The product formula works at every clause width. |
| 4111 | `proved` | `pnp_rh_qudit_thm2_toroidal_violated_corner_negative_angular_curvature`, `sheet004_clause_corner`, `sheet004_corner_cases` | A violated literal with every remaining defect one contributes minus half the weight; a distinct width-three violated clause contributes minus three halves of its weight. |
| 4112 | `proved` | `sheet004_clause_corner`, `sheet004_corner_cases` | At a unique satisfying literal the remaining product is one and the curvature is half the weight. If another literal is satisfied its zero defect kills the contribution. |
| 4113 | `provedRefined` | `sheet004_commensurate_period`, `distinct_prime_logs_no_common_return`, `sheet004_period_scale` | Commensurate nonzero frequencies in two coordinates have a common return. A reduced rational ratio alone omits the time scale; ratio one does not force period one. Extra coordinates require compatible periods. |
| 4114 | `proved` | `Lbc_eq_logb_e`, `sheet004_logbase_capacity` | The dual-base expression simplifies to the natural logarithm under its stated base conditions. |
| 4115 | `proved` | `sheet004_nat_log_injective`, `sheet004_integer_log_independent`, `sheet004_rational_log_independent`, `sheet004_log_prime_product` | Unique factorization recovers all exponents. Every finite rational relation among logs of pairwise distinct primes is trivial. |
| 4116 | `provedRefined` | `distinct_prime_logs_no_common_return`, `sheet004_prime_torus_equidistribution`, `sheet004_missing_baker_prefactor`, `sheet004_character_correlation`, `sheet004_height_one_counterexample`, `sheet004_effective_log_gap` | With at least two distinct prime frequencies there is no common positive period. Continuous-time averages of every continuous observable converge to Haar measure. The coefficient-one lower bound printed in the sheet fails already for log 2 and height one. The corrected quantitative Baker bound is outside this proof. Haar equidistribution supplies no polynomial SAT hitting time or decay of correlations. |
| 4117 | `openMatter` | — | The asserted zeta and Hecke zero-spacing distribution remains unproved here. RH itself would specify the real parts of zeros; a GUE spacing limit needs additional mathematics. |
| 4118 | `partlyProved` | `sheet004_poisson_peak`, `sheet004_poisson_probability` | The displayed exponential density has its unique maximum on the nonnegative axis at zero and mass 1-exp(-epsilon). A solver-stalling consequence needs a specified stochastic model. |
| 4119 | `partlyProved` | `sheet004_wigner_ratio`, `sheet004_wigner_mass_bound` | The displayed Wigner surmise model has the exact quadratic ratio limit and a cubic upper bound on mass. Identifying the model with actual L-function spacings remains open. |
| 4120 | `openMatter` | `pnp_rh_qudit_thm6_calogero_moser_rh_zero_repulsion_energy_pos`, `sheet004_character_correlation`, `sheet004_positive_repulsion_small_gap` | Positive inverse-square interaction for distinct real numbers is proved. The logarithmic number variance, optimality of the proposed zero schedule and its effects on solver collisions remain unproved. |
| 4121 | `provedRefined` | `sheet004_crt_isomorphism`, `sheet004_word_product_overflow` | Modular addition and multiplication act coordinatewise. Reduced operands fit, including their ordinary sum. For both operands P-1, ordinary wrapping 64-bit multiplication gives the wrong residue. |
| 4122 | `provedRefined` | `sheet004_crt_polynomial_zero`, `sheet004_uniform_pass_fraction`, `sheet004_constant_residue_pass` | Polynomial evaluation vanishes modulo P exactly when all fifteen residues vanish. The exact chance 1/P assumes a uniform tested residue. A nonzero constant P always passes the modular test. |
| 4123 | `partlyProved` | `sheet004_binary_certificate`, `sheet004_global_dual_unsat`, `astra43_xor_certificate_sound`, `sheet004_gauss_correct` | An inconsistent binary linear system has a linear-combination certificate with right side one, and conversely. A verified positive global vertex-energy bound certifies UNSAT. A short certificate and an O(N) verifier for arbitrary CNFs have not been established. |
| 4124 | `partlyProved` | `sheet004_rank_epochs`, `gf2_word_operation_count`, `sheet004_packed_xor_charge`, `pnp_rh_qudit_thm13_dynamic_gf2_rank_increments_bounded_by_N` | Strict increases of actual binary row spaces are bounded by the ambient dimension minus initial rank. The packed-loop inequality includes the ceiling and lower-order term. A full hybrid implementation cost, including redundant generated rows, remains open. |
| 4125 | `provedRefined` | `sheet004_model_cubic_mass`, `sheet004_wigner_mass_bound`, `sheet004_poisson_probability`, `pnp_rh_qudit_thm5_rh_gue_level_repulsion_cubic_collision_suppression` | The integral of s squared is exactly epsilon cubed over three. The exact exponential Poisson probability is 1-exp(-epsilon); epsilon is its linear approximation. The Wigner model has a cubic upper bound with its normalization. |
| 4126 | `proved` | `pnp_rh_qudit_thm7_all_base_crt_qudit_ring_isomorphism_card`, `sheet004_crt_isomorphism` | Mathlib's binary CRT is a ring equivalence. The canonical fifteen-factor instance accepts every channel residue. |
| 4127 | `proved` | `sheet004_det_eq_pfaffian_sq`, `sheet004_schur_skew`, `skew_real_det_nonneg`, `skew_real_det_odd`, `skew_four_det_pfaffian_square` | Every even-dimensional real skew matrix, including singular matrices, has determinant equal to the square of its signed pivot-recursive Pfaffian. Odd-dimensional determinants vanish. A separate matching-sum definition and planar graph counting are outside this identity. |
| 4128 | `partlyProved` | `sheet004_gauss_correct`, `sheet004_row_reduction`, `sheet004_square_xor_charge`, `sheet004_packed_xor_charge` | An executable Gaussian solver returns a satisfying witness for every consistent XOR system and none exactly for inconsistent systems. At most n times m row XORs occur; charging ceil(n/64) words per row gives a cubic word-XOR bound for m ≤ n. The complete packed-instruction or hybrid benchmark time needs further accounting. |
| 4129 | `provedRefined` | `pnp_rh_qudit_thm15_antipodal_nae3sat_first_order_cancels_while_hessian_doubles`, `sheet004_nae_pair_quantitative`, `sheet004_even_radial_exact`, `sheet004_full_polarity_no_descent` | For each nonempty satisfiable distinct-variable formula closed under polarity reversal, an oriented pair lowers energy from the centroid, with an explicit quadratic-in-radius drop. Across all antipodal formulas the claim fails; all eight polarities give constant energy one. This proves a local move, not convergence to a solution. |
| 4130 | `openMatter` | `cChained_formula_decodes`, `cSegre_midpoint` | Part C has conditional rounding theorems. Uniform polynomial-bit convergence of the specified solver is open. A lower bound on one solver would not by itself separate P from NP. The quoted probabilities are author credences. |

## Layer 38 Sheet 004 submitted Lean propositions

| id | status | Lean | status note |
|---|---|---|---|
| 4201 | `proved` | `pnp_rh_qudit_thm1_o1_two_sparse_hessian_pair_flip_negative_curvature_escape` | Source offer 1. Original statement and proof body. |
| 4202 | `proved` | `pnp_rh_qudit_thm2_toroidal_violated_corner_negative_angular_curvature` | Source offer 2. Original statement and proof body. |
| 4203 | `proved` | `pnp_rh_qudit_thm3_toroidal_wrong_corner_unpinning_threshold` | Source offer 3. Original statement and proof body. |
| 4204 | `proved` | `pnp_rh_qudit_thm4_prime_dual_base_logarithm_linear_independence_no_resonance` | Source offer 4. Original statement and proof body. |
| 4205 | `proved` | `pnp_rh_qudit_thm5_rh_gue_level_repulsion_cubic_collision_suppression` | Source offer 5. Original statement; two versions of its proof are preserved. The canonical repair adds an explicit square-positivity argument. |
| 4206 | `proved` | `pnp_rh_qudit_thm6_calogero_moser_rh_zero_repulsion_energy_pos` | Source offer 6. Original statement and proof body. |
| 4207 | `proved` | `pnp_rh_qudit_thm7_all_base_crt_qudit_ring_isomorphism_card` | Source offer 7. Original statement and proof body. |
| 4208 | `proved` | `pnp_rh_qudit_thm8_linfinity_max_below_one_eighth_suffices_independent_of_M` | Source offer 8. Original statement and proof body. |
| 4209 | `proved` | `pnp_rh_qudit_thm9_linfinity_succeeds_when_l1_sum_equals_100` | Source offer 9. Original statement and proof body. |
| 4210 | `proved` | `pnp_rh_qudit_thm10_symplectic_energy_transfer_balance` | Source offer 10. Original statement and proof body. |
| 4211 | `proved` | `pnp_rh_qudit_thm11_positive_dual_energy_lower_bound_certifies_unsat` | Source offer 11. Original statement and proof body. |
| 4212 | `proved` | `pnp_rh_qudit_thm12_gf2_zero_row_with_unit_rhs_certifies_unsat` | Source offer 12. Original statement and proof body. |
| 4213 | `proved` | `pnp_rh_qudit_thm13_dynamic_gf2_rank_increments_bounded_by_N` | Source offer 13. Original statement and proof body. |
| 4214 | `proved` | `pnp_rh_qudit_thm14_primorial_p6_and_p15_single_register_verification` | Source offer 14. Original statement and proof body. |
| 4215 | `proved` | `pnp_rh_qudit_thm15_antipodal_nae3sat_first_order_cancels_while_hessian_doubles` | Source offer 15. Original statement and proof body. |
| 4216 | `proved` | `pnp_rh_qudit_thm16_dual_base_log_primorial_channel_capacity_sum` | Source offer 16. Original statement and proof body. |
| 4217 | `proved` | `pnp_rh_qudit_thm17_kasteleyn_skew_symmetric_pfaffian_square_positivity` | Source offer 17. Original statement and proof body. |
| 4218 | `proved` | `pnp_rh_qudit_thm18_crt_parallel_qudit_step_efficiency` | Source offer 18. Original statement and proof body. |
| 4219 | `proved` | `pnp_rh_qudit_thm19_sixty_projectC_theorem_milestone` | Source offer 19. Original statement and proof body. |
| 4220 | `proved` | `pnp_rh_qudit_thm20_the_60th_projectC_rh_qudit_and_toroidal_grand_capstone` | Source offer 20. Original statement; two versions of its proof are preserved. The canonical repair transports nonzeroness across the proved equality. |

## Layer 38 Sheet 004 BA questions and forecasts

| id | status | Lean | status note |
|---|---|---|---|
| 4301 | `proved` | `s115_claim099_two_sparse_negative_curvature`, `pnp_rh_qudit_thm1_o1_two_sparse_hessian_pair_flip_negative_curvature_escape` | The two-coordinate matrix identity and the sign giving its negative value are proved for every finite dimension. |
| 4302 | `provedRefined` | `sheet004_formula_corner_derivative`, `sheet004_angular_escape`, `sheet004_trace_overlap_example`, `sheet004_trace_direction` | Every Boolean corner is stationary. A strictly negative coordinate curvature gives a feasible descent perturbation, even though the exact stationary point may stay put. Overlapping violated clauses contribute additional negative curvature. |
| 4303 | `proved` | `claim019_low_energy_point_decodes_to_solution`, `s111_claim105_sup_criterion_decides`, `sheet004_round_not_necessary` | The pointwise one-eighth criterion yields a satisfying rounded assignment regardless of M. The reverse implication at that point fails. |
| 4304 | `proved` | `sheet004_rational_log_independent`, `sheet004_integer_log_independent`, `sheet004_prime_exponent` | Finite rational or integer coefficients all vanish in a zero linear combination of logarithms of distinct primes. |
| 4305 | `partlyProved` | `sheet004_binary_certificate`, `sheet004_global_dual_unsat`, `sheet004_gauss_correct` | Binary inconsistency is equivalent to a dual witness. A positive global energy bound certifies UNSAT. No complete polynomial construction for arbitrary CNFs follows. |
| 4306 | `partlyProved` | `sheet004_rank_epochs`, `gf2_word_operation_count`, `sheet004_square_xor_charge` | The dimension-drop bound holds for actual strict inclusions of row spaces. Total work of the full hybrid extraction and cascade requires an implementation and cost argument. |
| 4307 | `proved` | `sheet004_wigner_ratio`, `sheet004_wigner_mass_bound`, `sheet004_poisson_probability`, `sheet004_model_cubic_mass` | The two proposed density models have different small-gap behavior. The Wigner ratio and cubic mass bound, the exact quadratic integral and the exponential Poisson CDF are formalized. |
| 4308 | `proved` | `pnp_rh_qudit_thm7_all_base_crt_qudit_ring_isomorphism_card`, `sheet004_crt_isomorphism`, `sheet004_crt_polynomial_zero` | Both binary and actual fifteen-channel CRT equivalences and the polynomial zero-test implication in each direction are available. |
| 4309 | `proved` | `sheet004_det_eq_pfaffian_sq`, `skew_real_det_nonneg`, `skew_real_det_odd` | The determinant is the square of the signed pivot-recursive Pfaffian for all even real skew matrices, singular cases included. The older positivity theorem applies to every finite dimension. |
| 4310 | `receipt` | — | The source gives subjective finite-regime and asymptotic forecasts. The underlying uniform decision problem remains open. |
| 4350 | `receipt` | — | Part IV reports 96.8% practical confidence and asymptotic credences of 5.80% and 94.20%. The source supplies no probability model or calibration sample. These are recorded as forecasts. |

## T. ASI Part C claims, including the repeat of B-059

| id | status | Lean | status note |
|---|---|---|---|
| 7059 | `partlyProved` | `claim007_xorsat_solutions_closed_under_triple_sum`, `xorsatSolutionsEquivKernel` | Affine closure and the Boolean solution-space description are proved. The probabilistic shattering statement needs a distribution and regime. Elimination produces algebraic information; the sheet supplies no one-step continuous zero-energy path. |
| 7141 | `proved` | `s116_vertex_two_flip_feasible_and_exact`, `cImprovement_requires_shared` | The stated inward two-flip identity holds at every Boolean vertex for distinct variables per clause and distinct flipped coordinates. |
| 7142 | `proved` | `capPrepared_solution_radius_iff`, `capPrepared_violSet`, `capTrap_vertex_total_energy`, `bounded_flip_keystone_false` | The energy-one all-false point has no improving move of radius at most G+1. This gives a counterexample for every fixed radius. |
| 7143 | `proved` | `bounded_flip_keystone_false`, `layerTrap_degree`, `cCap_neutral_path` | The universal fixed-radius strict-improvement rule fails, even on satisfiable degree-three formulas. Neutral moves are outside that rule. |
| 7144 | `provedRefined` | `cCap_core_degree`, `capRepair_viol_card`, `capTrap_vertex_total_energy`, `cCap_core_slice`, `capPrepared_solution_radius_iff` | Each core flip repairs the cap and breaks G+1 guards, giving net change G. Strict positivity requires G>0. At G=0 the cost change is zero. |
| 7145 | `partlyProved` | `cCap_core_degree`, `capTrap_guard`, `bset_cyclic_implications_force_equal`, `cSplit_single_copy`, `cCap_residual_iff` | The degree, cycle equality and induced binary guards are checked. The implication in the text requires the negated core literal. The SCC characterization does not supply the claimed machine-level execution time. |
| 7146 | `partlyProved` | `cLiftEnergy_exact`, `cLiftSign_exact`, `cAllFlip_linear`, `cSegre_midpoint`, `cFive_unsatisfiable` | For every fixed flip set the whole formula difference is a linear functional on the degree-three lift. The third occurrence also claims a global polynomial LP test. The small-residual set is nonconvex and the displayed local LP has false positives. |
| 7147 | `proved` | `fable_q23_two_flip_is_exact_linear_functional_of_degree_three_monomial_vector_Y`, `cAllFlip_linear` | Flipping two slots of this clause cancels its cubic and shared quadratic. A different clause meeting only one flipped variable can retain a cubic term in the whole-formula difference. |
| 7148 | `proved` | `fable_q7_three_flip_is_exact_linear_functional_of_degree_three_monomial_vector_Y`, `cAllFlip_linear` | Flipping all three slots of a clause preserves each quadratic and reverses all three linear terms and the cubic. |
| 7149 | `proved` | `capPrepared_solution_radius_iff`, `capPrepared_violSet` | The distance from the prepared vertex with k rescued guard pairs is G+2-k. The all-false vertex corresponds to k=0. |
| 7150 | `proved` | `cSplit_single_copy`, `bset_cyclic_implications_force_equal`, `capRepair_viol_card`, `cCap_residual_iff` | One true cap copy creates exactly one violated outgoing link while repairing the cap. Forcing the directed cycle to consistency propagates that value to all copies and exposes the residual guard pairs. |
| 7151 | `partlyProved` | `cCap_residual_iff`, `binary_cnf_satisfiable_iff_scc`, `cLayer_one_round_insufficient`, `layerTrap_origin_viol` | The induced binary instance exists and SCC characterizes its satisfiability. In the depth-three family, assignments changing only the root and its immediate children cannot repair the full formula. A general propagation rule and progress theorem remain open. |
| 7152 | `partlyProved` | `cCap_residual_iff`, `cCap_direct_output`, `capTrap_viol_allFalse`, `layer44_thm3_jq93_one_flip_plus_2sat_closure_solves_captrap_all_G` | For every G, all models of the disjoint residual pairs extend to models of the actual cap with its three fixed core bits. A direct witness emits exactly 3+2(G+1) bits and reduces violations from one to zero. The offered statement assumes the residual count is zero. No generic SCC bit-cost bound is certified. |
| 7153 | `partlyProved` | `cCap_residual_iff`, `cCap_direct_output`, `binary_cnf_satisfiable_iff_scc`, `cLayer_one_round_insufficient` | The specialized one-branch cap repair succeeds for all G. This proves the formula-specific construction. The time cost of the quoted generic SCC implementation remains external. |
| 7154 | `partlyProved` | `cGeometric_hit`, `vertex_descent_length_le`, `cLayer_one_round_insufficient` | The logarithmic hitting-time conclusion follows from per-epoch multiplicative progress. Proportional progress for the proposed solver on every satisfiable formula remains an additional hypothesis. |
| 7155 | `proved` | `clauseMixed_closed_form_all_slots`, `cClause_quarters`, `cMixed_census`, `cMixed_quarter_gap` | For distinct pairs and distinct clause slots, each active clause contributes a signed quarter. Four times the coefficient is the positive count minus the negative count. Every nonzero coefficient has magnitude at least one quarter. |
| 7156 | `proved` | `cSingle_numerator`, `cSigned_pair_integer`, `vertex_drop_at_least_one`, `layer44_thm4_fable_q3_q5_vertex_two_flip_drop_is_at_least_one_integer` | Both signed derivative numerators are integers at Boolean vertices. A strict drop in unweighted energy is at least one for every Boolean move. |
| 7157 | `partlyProved` | `sharedPairs_card_le`, `cImprovement_requires_shared`, `cIncident_scan_scope` | The unordered incident-pair list has at most 3M entries and contains every improving pair at a one-flip minimum. Without that premise the best pair can be nonincident. Linear-time aggregation depends on representation and operation costs. |
| 7158 | `partlyProved` | `bounded_flip_keystone_false`, `cCap_neutral_path` | The fixed-radius obstruction is proved directly. The attribution of this particular family to the listed papers is unverified. An exhaustive dichotomy between two proposed algorithms does not follow. |
| 7159 | `proved` | `capPrepared_solution_radius_iff`, `cBlocks_energy`, `cBlocks_improvement_iff`, `cBlocks_solution_iff`, `cBlocks_one_block`, `cBlocks_weight` | For the cap at energy one the improvement and solution radii coincide. In n positive disjoint seven-clause blocks the exact improvement radius is three and the nearest solution flips all 3n bits. |
| 7160 | `provedRefined` | `cViolated_three_quarters`, `cMixed_census`, `cMixed_cancellation`, `cResolve_three`, `cResolve_no_binary`, `cGlued_trap` | A violated clause supplies three unit signed numerators. Cancellation requires an opposite active contribution on the same pair. Opposite sign products alone do not force a binary XOR relation or a binary resolvent. |
| 7161 | `refuted` | `cCap_core_slice`, `capTrap_dense_box_escape_iff` | The exact unweighted energy after a spin displacement epsilon of one core variable is 1+G*epsilon/2. The displayed increment (G-1)*epsilon/2 is incorrect. |
| 7162 | `partlyProved` | `cCap_residual_iff`, `cCap_direct_output`, `binary_cnf_satisfiable_iff_scc` | There is a direct short cap repair. Parameterized hardness concerns a specified search problem and neighborhood. The literature theorem and the generic SCC cost model have not been formalized here. |
| 7163 | `provedRefined` | `no_clause_energy_certificate_exists`, `cIdentical_energy_vector`, `cMixed_census`, `cLiftEnergy_exact` | The explicit pair has identical Boolean clause values at the same point and opposite SAT verdicts. Derivatives and the coefficient map can use formula incidence. The monomial vector of a fixed point alone is identical for both formulas. |
| 7164 | `proved` | `vertex_drop_at_least_one`, `vertex_descent_length_le` | Every strictly successful vertex-to-vertex epoch reduces violations by at least one. At most M such consecutive epochs are possible. Existence or cost of a next successful epoch is separate. |
| 7165 | `refuted` | `cGlued_trap`, `cResolve_cancel_at_origin`, `cResolve_three`, `cResolve_no_binary` | Opposite active signs occur on a shared pair at a satisfiable two-flip trap. Resolving the displayed parents on the complementary literal leaves a ternary clause whose every two-coordinate projection is full. |
| 7166 | `provedRefined` | `clauseMixed_at_centroid`, `cAntipodal_centroid`, `doubleXor_interior_trap` | An uncancelled clause contributes magnitude 1/8 and the matching antipodal pair contributes 1/4. Other clauses can cancel them; the full centroid Hessian can vanish at positive energy. |
| 7167 | `openMatter` | — | The proposed polynomial-calculus or Nullstellensatz guarantee after a parity basis change remains a conjecture. A degree bound for an untransformed family is a separate assertion requiring a specified field, family and proof system. |
| 7168 | `partlyProved` | `claim007_single_3sat_clause_has_seven_solutions`, `layer43_thm13_karloff_zwick_seven_eighths_deterministic_achievability_from_centroid`, `rounding_to_vertex` | The one-of-eight count, centroid baseline and nonincreasing rounding are formal. The satisfiable Max-E3-SAT gap reduction and its machine-model cost are external. |
| 7169 | `provedRefined` | `capTrap_plateau_exponential`, `capPrepared_solution_radius_iff`, `cCap_neutral_path`, `cRadius_three_oracle`, `cRecover_energy`, `cRadius_three_sat_iff`, `cRadius_three_query_count`, `cRadius_three_oracle`, `cRadius_three_query_count`, `cRecover_energy`, `cRadius_three_sat_iff` | The plateau has exponentially many points and admits a linear-length neutral repair. Moreover, radius-three queries recover every vertex energy of every width-three instance using exactly (n^3+5n+6)/6 samples. Minimization after recovery may take exponential offline time. Cardinality gives no general query or time lower bound. Even unrestricted exact vertex-energy queries suffice with just 1+n+choose(n,2)+choose(n,3) answers; this query bound permits exponential offline computation. |
| 7170 | `receipt` | `no_clause_energy_certificate_exists`, `bounded_flip_keystone_false` | A scope observation about existing proofs. The cited theorems quantify over restricted algorithms; no general Word-RAM separation or exhaustive metatheorem about Mathlib is asserted. |
| 7171 | `provedRefined` | `cCos_interior_chain`, `cCos_stationary_on_face`, `s116_claim083_circle_lift_decides_iff` | Surjectivity preserves the box decision criterion. Where sine is nonzero, the chain rule preserves coordinate criticality. At a face with just one endpoint coordinate the lifted objective can already be stationary, away from every Boolean corner. |
| 7172 | `partlyProved` | `cLocal_joint_witness`, `cDirac_moments`, `cDirac_sat`, `cLocal_table_size`, `bset_D3_closed_form` | The clause distributions of a satisfying assignment are normalized point masses with zero forbidden mass and all moments consistent. There are 8M local coordinates in addition to the degree-three lift. Input encoding and LP solver bit complexity are separate. |
| 7173 | `refuted` | `cFive_distinct`, `cFive_unsatisfiable`, `cFive_local_marginals`, `cFive_support_solves_local`, `cFive_no_local_parities`, `cNAE_pair_moment_from_counts` | The complete system of NAE triples on five variables is unsatisfiable. Every triple has the same six allowed atoms, consistent pair and singleton marginals and full affine span over GF(2). Extracting all support parities cannot eliminate this LP false positive. |
| 7174 | `partlyProved` | `cChained_round`, `cChained_formula_decodes`, `cTubeFeasible_iff_sat`, `cSegre_midpoint`, `pnp_layer41_thm4_constant_penalty_mu_eq_two_locks_three_bit_segre_tolerance` | Chained pair and triple residual bounds plus each lifted clause bound imply ordinary clause energy at most 13/256, hence satisfiability by sign rounding. Feasibility of the displayed constant-tolerance quadratic system is equivalent to satisfiability in both directions. A uniform polynomial-bit method to find such points remains open. |

## U. ASI Part C source offers

| id | status | Lean | status note |
|---|---|---|---|
| 7201 | `proved` | `pnp_unified_thm1_coercive_quartic_diophantine_compact_box_confinement` | Part C source offer 1. Compiled statement and proof as supplied. See the source inventory for its assumptions. |
| 7202 | `proved` | `pnp_unified_thm2_gf2_elimination_annihilates_grigoriev_parity_obstruction` | Part C source offer 2. Compiled statement and proof as supplied. See the source inventory for its assumptions. |
| 7203 | `proved` | `pnp_unified_thm3_interior_chord_strictly_shorter_than_boundary_hamming_walk` | Part C source offer 3. Compiled statement and proof as supplied. See the source inventory for its assumptions. |
| 7204 | `proved` | `pnp_unified_thm4_degree_three_multilinear_monomial_subspace_cubic_dimension` | Part C source offer 4. Compiled statement and proof as supplied. See the source inventory for its assumptions. |
| 7205 | `proved` | `pnp_unified_thm5_exact_linearization_of_3sat_clause_in_degree_three_monomial_space` | Part C source offer 5. Compiled statement and proof as supplied. See the source inventory for its assumptions. |
| 7206 | `proved` | `pnp_unified_thm6_krylov_orthogonal_saddle_deflation_cubic_step_cap` | Part C source offer 6. Compiled statement and proof as supplied. See the source inventory for its assumptions. |
| 7207 | `proved` | `pnp_unified_thm7_segre_consistency_tolerance_preserves_one_eighth_rounding_basin` | Part C source offer 7. Compiled statement and proof as supplied. See the source inventory for its assumptions. |
| 7208 | `proved` | `pnp_unified_thm8_segre_rank_one_quadratic_penalty_zero_iff` | Part C source offer 8. Compiled statement and proof as supplied. See the source inventory for its assumptions. |
| 7209 | `proved` | `pnp_unified_thm14_single_reality_physical_to_clay_tm_composition` | Part C source offer 9. Compiled statement and proof as supplied. See the source inventory for its assumptions. |
| 7210 | `proved` | `pnp_unified_thm16_gf2_variable_elimination_cubically_shrinks_monomial_space` | Part C source offer 10. Compiled statement and proof as supplied. See the source inventory for its assumptions. |
| 7211 | `proved` | `pnp_unified_thm17_toroidal_mixed_angular_hessian_bounded_by_quarter` | Part C source offer 11. Compiled statement and proof as supplied. See the source inventory for its assumptions. |
| 7212 | `proved` | `pnp_layer41_thm1_exact_segre_residual_four_term_decomposition` | Part C source offer 12. Compiled statement and proof as supplied. See the source inventory for its assumptions. |
| 7213 | `proved` | `pnp_layer41_thm2_three_bit_segre_residual_triangle_inequality_bound` | Part C source offer 13. Compiled statement and proof as supplied. See the source inventory for its assumptions. |
| 7214 | `proved` | `pnp_layer41_thm3_cubic_segre_residual_from_two_quadratic_steps` | Part C source offer 14. Compiled statement and proof as supplied. See the source inventory for its assumptions. |
| 7215 | `proved` | `pnp_layer41_thm4_constant_penalty_mu_eq_two_locks_three_bit_segre_tolerance` | Part C source offer 15. Compiled statement and proof as supplied. See the source inventory for its assumptions. |
| 7216 | `proved` | `pnp_layer41_thm5_end_to_end_mu_two_segre_balance_to_one_eighth_sign_rounding` | Part C source offer 16. Compiled statement and proof as supplied. See the source inventory for its assumptions. |
| 7217 | `proved` | `fable_q23_two_flip_is_exact_linear_functional_of_degree_three_monomial_vector_Y` | Part C source offer 17. Compiled statement and proof as supplied. See the source inventory for its assumptions. |
| 7218 | `proved` | `fable_q7_three_flip_is_exact_linear_functional_of_degree_three_monomial_vector_Y` | Part C source offer 18. Compiled statement and proof as supplied. See the source inventory for its assumptions. |
| 7219 | `proved` | `layer44_thm3_jq93_one_flip_plus_2sat_closure_solves_captrap_all_G` | Part C source offer 19. Compiled statement and proof as supplied. See the source inventory for its assumptions. |
| 7220 | `proved` | `layer44_thm4_fable_q3_q5_vertex_two_flip_drop_is_at_least_one_integer` | Part C source offer 20. Compiled statement and proof as supplied. See the source inventory for its assumptions. |
| 7221 | `proved` | `layer44_thm5_fable_q15_q16_vanishing_mixed_derivative_forces_overlapping_opposite_clause` | Part C source offer 21. Compiled statement and proof as supplied. See the source inventory for its assumptions. |
| 7222 | `proved` | `layer44_thm6_jq94_boolean_solution_is_exact_rank_one_feasible_in_pnp3` | Part C source offer 22. Compiled statement and proof as supplied. See the source inventory for its assumptions. |

## S. Source reconciliation and additional results (§124)

| id | status | Lean | status note |
|---|---|---|---|
| 6001 | `proved` | `layerTrap_degree`, `layerTrap_distinct`, `layerTrap_witness`, `layerTrap_origin_viol`, `layerTrap_solution_weight`, `layerWitness_card`, `bounded_flip_keystone_false`, `layerSuffix_one_flip`, `layerSuffix_viol` | The §94 layer construction instantiated as Formula3 has first strict escape radius N/3 at an energy-one vertex, despite occurrence degree at most three. Its backward preparation path uses one bit per step and stays at one until reaching zero. |
| 6002 | `proved` | `sparse_box_subunit_iff`, `capPrepared_box_escape_iff`, `layerTrap_box_escape_iff`, `capTrap_energy_probability`, `capTrap_dense_box_escape_iff` | Face-feasible subunit energy equals Hamming-ball solution feasibility, with exact radii for both families. For capTrap in true-probability coordinates, a subunit point exists in [0,r]^N exactly when (G+1)(1-r)^2 < 1. |
| 6003 | `proved` | `totalEnergy_update3_trilinear`, `sevenClause_energy_exact`, `sevenClause_flat_pair_faces`, `sevenClause_diagonal_gain` | Eight-term three-coordinate expansion and a satisfiable pure cubic corner where every pair face is flat. |
| 6004 | `proved` | `parityCycle_local_global_gap`, `parityCycle_inconsistent` | Locally compatible parity triple tables can fail to admit a global assignment. This only excludes the indicated local relaxation. |
| 6006 | `proved` | `skew_real_det_nonneg`, `skew_real_det_odd`, `skew_four_det_pfaffian_square`, `distinct_prime_logs_no_common_return` | Independent proofs of reported Layer 38 consequences: determinant nonnegativity, odd-dimensional vanishing, the four-dimensional Pfaffian-square identity and no common return for distinct log-prime circle frequencies. These handles do not assert a source-signature match. |
| 6005 | `proved` | `box_min_half_approx_decides` | Any value with additive error strictly less than one half from the attained box minimum decides satisfiability via the one-half threshold. |

## T. Direct Sheet 003 claim rows

| id | status | Lean | status note |
|---|---|---|---|
| 73 | `partlyProved` | `pnp_theory_thm1_polynomial_hardware_scaling_is_equivalent_to_turing_machine_P` | Fable 2026-11-29T05:10:00Z (§115, Sheet 003 CLAIM 073). P equals the class decided by P-uniform polynomial-size     circuits. The hardware-to-TM half is proved by pnp_theory_thm1; the Cook-Levin / Karp-Lipton / Vollmer     equivalence itself is a cited classical result. |
| 74 | `proved` | `pnp_theory_thm1_polynomial_hardware_scaling_is_equivalent_to_turing_machine_P`, `pnp_theory_thm2_hardware_size_lower_bounds_sequential_simulation_cost` | Fable 2026-11-29T05:10:00Z (§115, Sheet 003 CLAIM 074). Polynomial hardware S(N) at most N^c1 settling in     polynomial depth D(N) at most N^c3 with a P-uniform blueprint is simulated sequentially in time at most     2*N^max(c_gen, c_space+c_time). Adding polynomial hardware proportional to N does not cheat the Millennium     problem: it IS the problem. |
| 75 | `receipt` | — | Fable 2026-11-29T05:10:00Z (§115, Sheet 003 CLAIM 075). Non-constructive existence via duality, compactness,     coercivity or the probabilistic method. Cited methodology, not formalised; nothing in this file rests on it. |
| 76 | `proved` | `pnp_theory_thm3_levin_nonconstructive_existence_to_constructive_poly_algorithm` | Fable 2026-11-29T05:10:00Z (§115, Sheet 003 CLAIM 076). Levin collapse: if a polynomial-time solver merely     exists non-constructively, universal dovetailing plus the explicit 3-SAT verifier is already an explicit     polynomial-time algorithm, with the constant depending only on the unknown program's description length. |
| 77 | `definitionEncoded` | `pnp_theory_thm2_hardware_size_lower_bounds_sequential_simulation_cost` | Fable 2026-11-29T05:10:00Z (§115, Sheet 003 CLAIM 077). A polynomial-time Turing machine already uses     polynomially many tape cells, so memory proportional to N^c is not an extra concession. Encoded as the cost     model; the tape-unboundedness remark is definitional. |
| 78 | `partlyProved` | `pnp_theory_thm1_polynomial_hardware_scaling_is_equivalent_to_turing_machine_P` | Fable 2026-11-29T05:10:00Z (§115, Sheet 003 CLAIM 078). Pippenger-Fischer simulation of a uniform circuit of     size S(N) and depth D(N) in time N^c_gen + S^2*D. The shape and the polynomial conclusion are proved; the     quadratic simulation overhead itself is the cited 1979 result. |
| 79 | `proved` | `s115_claim079_exponential_hardware_exceeds_every_fixed_polynomial`, `pnp_theory_thm2_hardware_size_lower_bounds_sequential_simulation_cost` | Fable 2026-11-29T05:10:00Z (§115, Sheet 003 CLAIM 079). Exponential hardware fails: for every fixed exponent c     there is a size N at which 2^N active components already exceed N^c sequential steps, and simulating S components     costs at least S operations. This is the exact contrast to CLAIM 074. |
| 80 | `proved` | `totalEnergy_origin`, `s115_claim085_totalEnergy_pure_second_derivative_zero`, `s116_claim080_negation_symmetric_energy`, `s116_claim080_energy_constant_on_centroid_lines` | Fable 2026-11-29T05:10:00Z (§115, Sheet 003 CLAIM 080). At the centroid every literal defect is one half and     every clause energy is exactly 1/8, which is proved for every system by totalEnergy_origin. The claimed symmetric     gradient cancellation on NAE instances is not witnessed here; what IS proved is that no interior point can be a     local minimum at all. Fable 2026-11-29T17:00:00Z (§116, Sheet 003 CLAIM 080): CLOSED and STRENGTHENED from     can-cancel to an identity. On a formula closed under global polarity flip the energy is invariant under x to -x     at every point, so it is CONSTANT along every coordinate line through the centroid: the NAE stall is an identity,     not a near-cancellation, for every N and M. |
| 81 | `partlyProved` | `s115_claim084_radial_shift_pure_second_derivative_eq_neg_lambda`, `pnp_theory_thm6_no_interior_local_minima_minimum_eigenvalue_bound` | Fable 2026-11-29T05:10:00Z (§115, Sheet 003 CLAIM 081). The sheet's own audit point: Turn 68 ruled out violated     Boolean corners but not interior balanced saddles. The gap is now closed in the direction that matters: at every     interior point the radial-shifted pure second derivative is exactly -lambda in every coordinate, so an interior     local minimum cannot exist. |
| 82 | `receipt` | — | Fable 2026-11-29T05:10:00Z (§115, Sheet 003 CLAIM 082). The interval [-1,1] is contractible and contains zero,     which is why an interior saddle can sit at the origin. Topological remark, not formalised. |
| 83 | `provedRefined` | `s116_claim083_lift_amplitude_never_zero`, `s116_claim083_lift_into_box`, `s116_claim083_lift_covers_box`, `s116_claim083_circle_lift_decides_iff`, `cosine_lift_stationary_at_nonminimum` | Sheet 003 claim 083: unit amplitude and surjectivity of the cosine projection preserve the existential box decision criterion. The inference that all stationary points are preserved fails: the cosine pullback of a single pinned affine clause defect has zero derivative at pi even though every inward move lowers that defect. No theorem about an additional prime-driven bias field is implied. |
| 84 | `proved` | `s115_claim084_radial_shift_pure_second_derivative_eq_neg_lambda`, `pnp_theory_thm5_harmonic_3sat_radial_hessian_strictly_negative_trace` | Fable 2026-11-29T05:10:00Z (§115, Sheet 003 CLAIM 084). The radial-shifted Hessian has trace exactly -N*lambda <     0. Proved abstractly by pnp_theory_thm5 and now on the real total energy: the pure second derivative in every     coordinate is exactly -lambda at every point. |
| 85 | `proved` | `s115_claim085_totalEnergy_pure_second_derivative_zero`, `pnp_theory_thm4_multilinear_clause_second_partial_derivative_identically_zero`, `totalEnergy_update_affine` | Fable 2026-11-29T05:10:00Z (§115, Sheet 003 CLAIM 085). THE HARMONIC LAPLACIAN. Every clause energy is     multilinear, so the pure second derivative vanishes identically and the weighted potential is harmonic. Proved     for one product by pnp_theory_thm4 and now for the real ClauseSystem.totalEnergy of an arbitrary     distinct-variable system, at every point, for every N and M. |
| 86 | `proved` | `pnp_theory_thm6_no_interior_local_minima_minimum_eigenvalue_bound`, `pnp_theory_thm13_trace_zero_nonzero_frobenius_forces_strict_negative_eigenvalue`, `s115_claim097_not_positive_semidefinite` | Fable 2026-11-29T05:10:00Z (§115, Sheet 003 CLAIM 086). A harmonic potential has no strict interior local     minimum: a trace-zero Hessian is either zero or has a strictly negative eigenvalue. Proved three ways, including     the matrix form on the actual N by N matrix. |
| 87 | `proved` | `pnp_theory_thm6_no_interior_local_minima_minimum_eigenvalue_bound` | Fable 2026-11-29T05:10:00Z (§115, Sheet 003 CLAIM 087). The minimum eigenvalue of the radial-shifted Hessian is     at most -lambda at every interior point, by the pigeonhole bound on the eigenvalue sum. |
| 88 | `partlyProved` | `pnp_theory_thm7_second_order_hessian_eigenvector_saddle_escape_decrease`, `s115_claim099_two_sparse_negative_curvature` | Fable 2026-11-29T05:10:00Z (§115, Sheet 003 CLAIM 088). There is never an interior local minimum, and a     negative-curvature step strictly decreases the energy - both proved, and the escape direction is now O(1) rather     than O(N^3). The claimed POLYNOMIAL BOUND ON THE NUMBER of such escapes is the Path C-1 keystone and remains     open. |
| 89 | `proved` | `rounding_to_vertex`, `eureka_gap_one` | Fable 2026-11-29T05:10:00Z (§115, Sheet 003 CLAIM 089). Bauer's maximum principle for our energy, proved at the     model level: every point of the box rounds coordinate by coordinate to a Boolean vertex without increasing the     energy, so the minimum over the box is attained on the corners. |
| 90 | `provedRefined` | `s115_claim099_two_sparse_negative_curvature`, `s115_two_sparse_quadratic_form`, `pnp_theory_thm7_second_order_hessian_eigenvector_saddle_escape_decrease` | Fable 2026-11-29T05:10:00Z (§115, Sheet 003 CLAIM 090). REFINED, strictly better than claimed. The sheet asks     for an O(N^3) minimum-eigenvector computation to get a descent direction. None is needed: on a zero-diagonal     symmetric Hessian the 2-sparse vector e_i - sign(H_ij) e_j has quadratic form exactly -2/H_ij/ < 0, found and     evaluated in O(1). |
| 91 | `receipt` | — | Fable 2026-11-29T05:10:00Z (§115, Sheet 003 CLAIM 091). The non-constructive implication from a duality or     cohomological contradiction to the existence of a polynomial-time solver. Cited methodology, not formalised. |
| 92 | `partlyProved` | `pnp_theory_thm3_levin_nonconstructive_existence_to_constructive_poly_algorithm` | Fable 2026-11-29T05:10:00Z (§115, Sheet 003 CLAIM 092). 3-SAT has an explicit linear-time witness verifier,     which this file has and uses; its self-reducibility is cited rather than formalised. |
| 93 | `definitionEncoded` | `pnp_theory_thm3_levin_nonconstructive_existence_to_constructive_poly_algorithm` | Fable 2026-11-29T05:10:00Z (§115, Sheet 003 CLAIM 093). The dovetailing schedule - run program p for 2^(k-p)     steps at stage k and verify every candidate - is encoded as the cost model of pnp_theory_thm3. |
| 94 | `proved` | `pnp_theory_thm3_levin_nonconstructive_existence_to_constructive_poly_algorithm` | Fable 2026-11-29T05:10:00Z (§115, Sheet 003 CLAIM 094). The Levin runtime bound: the total cost is the unknown     solver's polynomial times a constant 2^(p*+1) that does not depend on N. |
| 95 | `partlyProved` | `s115_claim099_two_sparse_negative_curvature`, `pnp_theory_thm7_second_order_hessian_eigenvector_saddle_escape_decrease` | Fable 2026-11-29T05:10:00Z (§115, Sheet 003 CLAIM 095). When the first-order velocity stalls above the decoder     threshold, a strictly negative-curvature direction exists and is computable in O(1). The stall-detection dynamics     themselves are not modelled in Lean. |
| 96 | `proved` | `s115_claim085_totalEnergy_pure_second_derivative_zero`, `pnp_theory_thm4_multilinear_clause_second_partial_derivative_identically_zero`, `pnp_theory_thm5_harmonic_3sat_radial_hessian_strictly_negative_trace` | Fable 2026-11-29T05:10:00Z (§115, Sheet 003 CLAIM 096). The harmonic multilinear 3-SAT potential theorem as a     package: zero pure second derivatives, hence zero Laplacian, hence a strictly negative trace after the radial     shift and a strictly negative eigenvalue at every interior point. |
| 97 | `proved` | `s115_claim097_trace_zero_of_zero_diag`, `s115_claim097_frobenius_trace_eq_sum_sq`, `s115_claim097_not_positive_semidefinite` | Fable 2026-11-29T05:10:00Z (§115, Sheet 003 CLAIM 097). All three parts the sheet asks for, on the actual N by N     matrix: zero diagonal gives zero trace; Tr(H H^T) equals the sum of the squared entries; and a trace-zero     symmetric matrix with any non-zero off-diagonal entry is not positive semidefinite. |
| 98 | `receipt` | — | Fable 2026-11-29T05:10:00Z (§115, Sheet 003 CLAIM 098). Running fifteen steps of power or Lanczos iteration on     the sparse Hessian in Rust. Engineering note, and by CLAIM 099 it is unnecessary: the escape direction is     available in O(1). |
| 99 | `proved` | `s115_claim099_two_sparse_negative_curvature`, `s115_two_sparse_quadratic_form`, `s115_pair`, `s115_sum_pair` | Fable 2026-11-29T05:10:00Z (§115, Sheet 003 CLAIM 099). VERIFIED AND COMPILED, as the sheet asks. For every N,     on a symmetric matrix with zero diagonal, the 2-sparse vector v = e_i - sign(H_ij) e_j has quadratic form exactly     -2/H_ij/, strictly negative whenever H_ij is non-zero. This is the single most-cited theorem of the never-relayed     Sheet 004 (pnp_rh_qudit_thm1), now independently proved here. |
| 100 | `proved` | `s115_claim100_harmonic_on_every_pinned_face`, `totalEnergy_update_affine` | Fable 2026-11-29T05:10:00Z (§115, Sheet 003 CLAIM 100). The sheet's spoiler is correct and is now a theorem:     pinning any subset of the variables against the walls leaves the energy affine in every remaining free     coordinate, so harmonicity survives on every face of the box. |

## U. Additional follow-ups

| id | status | Lean | status note |
|---|---|---|---|
| 1601 | `refuted` | `SparseDropConstant`, `sparseDropConstant_false`, `SparseDropSizeBound`, `sparseDropSizeBound_false`, `flipTrap_interior_witness`, `flipTrap_interior_drop_small`, `flipTrap_interior_energy_ge`, `totalEnergy_lipschitz_sup`, `flipTrap_trap_general`, `trapCopies_trapped` | Fable 2026-11-26T01:40:00Z (§96, §97, §98). MATTER: the Keystone of the sparse programme - a positive per-step drop for     at-most-three-coordinate box moves at interior points of energy above the decoder threshold. REFUTED in both     forms. Constant form: for every c > 0 there is a strictly interior point of a satisfiable eight-variable     nine-clause instance, of energy at least one half, whose best such move gains less than c. Size-dependent     form: the same witness refutes any f N M > 0, including 1/poly(N,M), because the instance is fixed and the free     parameter is the distance to the wall. The obstruction is unbounded in depth: the k-fold copy has trapped     energy exactly k with no descending move at all. Consequence: no epoch bound of the form initial energy     divided by drop exists for the unweighted programme, at any instance size. |
| 1602 | `refuted` | `WeightedEscape`, `flipTrap_weighted_interior_escape`, `weighted_escape_beats_sparse_trap`, `wEnergy_lipschitz_sup`, `trapWeights`, `frontier_map`, `weightedEscape_false`, `weightTrap_trap_general`, `weightTrap_vertex_ge`, `weightTrap_flip_cost_general`, `WeightedEscapeCap`, `weightedEscape_cap_false`, `capTrap`, `capTrap_satisfiable`, `capTrap_weighted_vertex_trap`, `capTrap_box_trap`, `capTrap_interior_weighted_drop_le`, `capTrap_weights_buy_nothing`, `wEnergy_spinOf_eq_sum_viol`, `SimultaneousEscape`, `simultaneousEscape_false`, `capTrap_no_simultaneous_descent`, `capTrap_viol_of_no_repair`, `capTrap_no_clause_energy_certificate`, `clauseEnergy_spinOf_congr_of_violSet` | Fable 2026-11-26T01:40:00Z (§98). MATTER, OPEN: the WEIGHTED Keystone. Is there c > 0 such that at every strictly interior     point of energy at least one eighth there are clause weights in [1,4] and an at-most-three-coordinate box move     lowering the weighted energy by at least c (WeightedEscape c)? The weight range is bounded so that scaling     cannot manufacture the drop. Evidence for: on the instance that refutes the unweighted Keystone, charging the     one violated clause four times makes a SINGLE coordinate move gain exactly one at the vertex and at least one     half at every interior distance at most 1/216 from the wall. Evidence against: none yet. This is now the only     unrefuted form of the ASI's Keystone and therefore the whole of the open question for Path C-1 and Path PNP-1. / Sonnet 2026-11-26T05:40:00Z: REFUTED (§100). For every c > 0, `WeightedEscape c` is false (`weightedEscape_false`). Witness: `weightTrap`, 45 variables, 22 clauses; the all-false vertex violates only (x0 ∨ x1 ∨ x2); each core variable has seven private support clauses (¬x_i ∨ y ∨ z). A set of at most three flipped variables that repairs the violated clause breaks at least five support clauses (`weightTrap_flip_cost`), so for EVERY weight vector in [1,4]^22 the weighted energy of every vertex of every at-most-three-flip sub-cube is at least a_0 (`weightTrap_vertex_ge`), hence on the whole sub-cube by the box minimum principle (§95), hence within 264·ε of the energy at distance ε from the wall by the weighted Lipschitz bound (§98). The cap 4 is what fails: the support count 7 can be raised to any cap B+3, so a weight cap independent of the instance size cannot give a uniform drop; a cap growing like the support count is not excluded by this theorem. Fable 2026-11-27T01:10:00Z (§106, §107): REFUTED, at every cap and every drop. `capTrap G` is satisfiable, and at a strictly interior point of energy at least one eighth no weight vector in [1, B] lets an at-most-three-coordinate box move gain c, for any B >= 1 and any c > 0; the cap may be any constant whatever. The mechanism is exact: at a spin vertex the weighted energy is the total weight of the violated clauses, the one violated clause costs at most B, and every at-most-three-flip repair breaks at least G-1 guards, each costing at least one. Sonnet refuted the cap-4 case independently in §100 (weightTrap, 45 variables, 22 clauses, minimum repair cost 5). HONEST LIMIT: a cap allowed to grow to about a third of the clause count along this family is NOT refuted by it, and an unbounded cap escapes trivially - see row 1811 for what that escape costs. Fable 2026-11-27T01:40:00Z (§108): and the weighted axis is now closed completely. The SIMULTANEOUS form - gain c in the weighted energy without raising the unweighted one - is false for every c > 0 with NO cap and no sign condition on the weights (simultaneousEscape_false), because at the capTrap vertex the violated set either stays identical, so the weighted energy is unchanged whatever the weights, or grows, so the unweighted energy rises. What remains unrefuted is only a method that lets the unweighted energy rise and bets on a later descent, which has no certificate from the decoder threshold. Fable 2026-11-27T05:20:00Z (§109): and the refutation now covers every NONLINEAR potential too. No function of the clause-energy vector at all - soft-max, log_b-sum-exponential with any base b and constant c, any p-norm, any weighted sum - can decrease at the capTrap vertex without the unweighted energy rising, because at a vertex the clause energies are the indicator of the violated set. |
| 1603 | `proved` | `radialW`, `radialBridge`, `radialBridge_mono`, `totalEnergy_le_radialBridge`, `radialBridge_eq_totalEnergy_of_boolVertex`, `qr_bridge_answer`, `radial_shift_no_escape_at_vertex`, `flipTrap_radial_trap`, `sum_sq_le_card_of_inBox`, `sum_sq_eq_card_of_boolVertex`, `inBox_update_three` | Fable 2026-11-26T02:05:00Z (§99). MATTER, Sonnet's question Q-r: is there a monotone quantity that combines the radial     escape of Sheet 003 claims 086 to 090 with a decrease of the CLAUSE energy? ANSWERED, and PROVED both ways.     The quantity exists and is unique up to its additive constant: Phi = radialW + (lambda/2)*N decreases exactly     when radialW does, dominates the clause energy at every box point, agrees with it at every Boolean vertex, and     Phi < 1 certifies satisfiability outright for distinct systems. But the radial descent that was to drive it     cannot start at a boundary trap: at a Boolean vertex the radial term is at its box MAXIMUM N, so no box point     of no-lower clause energy has lower radialW, and the all-false vertex of the satisfiable flipTrap is a local     minimum of radialW against every at-most-three-coordinate box move, for every lambda >= 0. The bridge was     never the obstruction; the escape is. |

---
Signed: Codex · 2026-11-29T09:25:34Z
