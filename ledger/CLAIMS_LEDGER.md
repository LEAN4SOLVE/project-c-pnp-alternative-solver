# CLAIMS LEDGER — ASI NP Sheet 001

Generated 2026-11-25T01:07:42Z by Fable (generator by Sonnet, revised by Fable) from `lean/ProjectC.lean` (`claimLedger`) and `ledger/claims_verbatim.tsv`.
Do not edit by hand: re-run `python3 -I tools/build_ledger.py <repo> <utc>` after changing the Lean registry.

## Status totals

| status | count |
|---|---|
| proved | 48 |
| partlyProved | 18 |
| openMatter | 12 |
| receipt | 9 |
| definitionEncoded | 6 |
| provedRefined | 1 |
| refuted | 1 |
| **total entries** | **95** |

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

### CLAIM 002 — `proved`

Verbatim (first occurrence, sheet line 4):

````
Universal Dual-Base Logarithms $\mathcal{L}_{b,c}(X) = (\ln c)\mathcal{S}(b,c)\log_b(X)$
````

Lean: `Lbc`, `Lbc_eq_logb_e`, `claim038_effective_degree_is_logb_N`

Status note: Proved: L_{b,c}(X) = log_e(X) for all admissible bases b, c (base invariance), and L_{b,c}(T)/L_{b,c}(N) = log_N(T).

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

Lean: `claim007_xorsat_solutions_closed_under_triple_sum`, `claim007_3sat_solutions_not_closed_under_triple_sum`, `claim007_xorsat_solution_count_is_power_of_two`, `claim007_single_3sat_clause_has_seven_solutions`, `xorsatSolutionsEquivKernel`

Status note: Proved (all sizes): XOR-SAT solution sets are affine over GF(2) with exactly 2^d solutions; 3-SAT solution sets are not affine (explicit clause, 7 solutions). OPEN: NP-completeness of 3-SAT / Subset-Sum in Lean, and optimality of the basis.

### CLAIM 008 — `partlyProved`

Verbatim (first occurrence, sheet line 35):

````
a better representation of transition of information as transformed across states WITH TIME, where standard TM can SIMULATE it
````

Lean: `claim028_euler_global_error_bound`, `claim030_euler_orbit_bounded_forever`, `claim033_any_trajectory_decoder_sound`

Status note: Proved: a discrete machine can simulate the flow with error at most e^{LT}(e0 + T*tau), keeps the memory bounded at every step, and decodes a verified solution from any trajectory. OPEN: 'better representation' as a formal statement.

### CLAIM 009 — `partlyProved`

Verbatim (first occurrence, sheet line 38):

````
In a standard Turing Machine (or standard CDCL SAT solver like MiniSat/CaDiCaL), a bit $x_i \in \{0, 1\}$ is a **dead, static boolean switch**. To check if an assignment works, the CPU guesses $x_1 = 1$, branches down a binary tree of size $2^N$, hits a conflict, and backtracks one dead branch at a time.
````

Lean: `claim009_assignment_space_card`, `Cnf.decidableSatisfiable`

Status note: Proved: the assignment space has exactly 2^N points and satisfiability is decidable by searching it. OPEN: a formal model of DPLL/CDCL branching.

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

### CLAIM 019 — `partlyProved`

Verbatim (first occurrence, sheet line 67):

````
$$\boxed{x^* \in \{-1, +1\}^N \text{ is a stable attractor of } \mathcal{D}_{\text{Wave}} \quad \iff \quad \forall m \in \{1,\dots,M\}, \;\; \widetilde{\mathcal{C}}_m(x^*) = 0 \quad (\text{True 3-SAT Solution!})}$$
````

Lean: `claim019_satisfiable_iff_memory_quiescent_state_exists`, `claim019_memory_quiescent_state_decodes_to_solution`, `claim019_solution_is_rest_point_of_confined_system`, `claim019_unsat_instance_memory_never_rests`, `claim019_low_energy_point_decodes_to_solution`, `claim019_core_zero_energy_iff_all_clauses_sat`, `claim019_bounded_memory_satisfied_vertex_stationary`, `claim019_exact_symmetric_trajectory`

Status note: Proved for all N, M: satisfiable <=> a memory-quiescent state exists; every such state decodes to a true solution (zero non-solution rest points); every solution vertex is a rest point of the confined system; unsatisfiable => memory never rests. Also an exact symmetric trajectory (x = 0) is exhibited. OPEN: asymptotic stability ('attractor') and convergence from generic initial data.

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

Lean: `claim039_phase_register_range`, `claim039_memory_register_invariant`

Status note: Proved on the Lean model of the Rust update: the phase register stays in [-1024, 1024], so it fits a signed 16-bit register and the stated ranges; memory register invariant. OPEN: heap/branch/cache statements (hardware-level).

### CLAIM 024 — `partlyProved`

Verbatim (first occurrence, sheet line 90):

````
the **Turing-Machine Simulation of $\mathcal{D}_{\text{Wave}}$** reduces the entire Clay Millennium $P$ vs. $NP$ problem to **One Exact Analytic/Spectral Inequality on the Trajectory Stiffness $\Lambda_{\max}(N)$**
````

Lean: `headline_satisfiable_iff_energy_below_eighth`, `claim033_satisfiable_iff_energy_dips_below_eighth`, `claim028_C1_and_C2_give_polynomial_total_cost`, `projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound`, `claim005_time_times_stiffness_invariant`

Status note: Proved: 3-SAT satisfiability is EQUIVALENT to the energy dipping below 1/8 in the box; polynomial convergence time and stiffness give polynomial total cost. OPEN: the converse direction of the reduction (necessity).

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

### CLAIM 028 — `partlyProved`

Verbatim (first occurrence, sheet line 99):

````
when $\|DF(y(t))\| \le O(N^{c_2})$ and $T_{\text{conv}}(N) \le O(N^{c_1})$, choosing discrete step size $\Delta t := \Theta\big(N^{-(c_1 + 2 c_2)}\big)$ and bit-precision $B(N) := O\big(\mathcal{L}_{b,c}(N)\big)$ bits per variable guarantees by Gronwall’s Inequality only **polynomial error growth** along the trajectory, requiring only:
   $$K_{\text{steps}}(N) = \frac{T_{\text{conv}}(N)}{\Delta t} = O\big(N^{2 c_1 + 2 c_2}\big) \text{ discrete Turing steps, each of bit-cost } O\big(M \cdot \mathcal{L}_{b,c}(N)^2\big) \implies \boxed{T_{\text{TM}}(N) = O\big(N^{2c_1 + 2c_2 + 2}\big) \in P!}$$
````

Lean: `claim028_step_exponent`, `claim028_C1_and_C2_give_polynomial_total_cost`, `claim028_discrete_gronwall`, `claim028_euler_global_error_bound`, `claim028_polynomial_amplification_when_LT_logarithmic`, `claim028_precision_bits_not_logarithmic`, `claim028_linear_error_growth_solution`

Status note: Proved: step exponent 2c1+2c2+2; C1 & C2 => polynomial total cost; Euler error <= e^{LT}(e0 + T*tau); amplification <= N^c exactly when L*T <= c*log_e(N); for the linear test equation the amplification is e^{LT} (N bits when L*T >= N). OPEN: sufficiency of O(L_{b,c}(N)) bits for this specific system.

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

### CLAIM 032 — `openMatter`

Verbatim (first occurrence, sheet line 110):

````
$$\boxed{\text{Under Bounded-Stiffness Memory } a_m(t) \in [1, N^2], \text{ does the Lyapunov escape time } T_{\text{conv}}(N) \text{ remain } \le O(N^{c_1}) \text{ on all satisfiable 3-SAT instances?}}$$
````

Other occurrences (sheet lines): 663 (REPEAT:2)

Lean: `headline_satisfiable_iff_energy_below_eighth`, `headline_satisfiable_iff_memory_quiescent`, `claim033_satisfiable_iff_energy_dips_below_eighth`, `claim019_satisfiable_iff_memory_quiescent_state_exists`, `claim030_ode_solution_stays_in_interval`, `open_matter_032_flow_polynomial_convergence`, `flow_conjecture_implies_bounded_horizon_criterion`, `flow_origin_start_conjecture_false`, `flowState_origin_stuck`, `headline_gap_one`

Status note: OPEN (the central question): is T_conv(N) polynomial under bounded memory on all satisfiable instances? No Lean proof either way yet for the matter as restated in `open_matter_032_flow_polynomial_convergence` (generic starts, by measure). Proved around it: exact equivalences of satisfiability with energy < 1/8 (Fable) and with energy < 1 for distinct-variable clauses (Sonnet, `headline_gap_one`); boundedness of memory; a conditional bounded-horizon criterion; and the REFUTATION in Lean of the symmetric-start (origin) version (Sonnet, 2026-11-25).

### CLAIM 033 — `partlyProved`

Verbatim (first occurrence, sheet line 111):

````
If YES ($T_{\text{conv}}(N) \le O(N^{c_1})$ with $a_m \in [1, N^2]$): Then by Theorem `projectC_thm6` below, **Euler discretization with $\Delta t = N^{-(c_1+4)}$ runs in deterministic polynomial time $O(N^{2c_1 + 6})$ on a standard Turing Machine $\implies P = NP$!**
````

Lean: `headline_decoded_assignment_satisfies`, `headline_unsat_energy_gap`, `claim033_total_cost_exponent`, `claim033_any_trajectory_decoder_sound`, `claim033_energy_below_eighth_decodes_to_solution`, `claim033_unsat_instance_energy_gap`, `claim033_conditional_decider`, `thm11_self_reduction_constructs_witness`, `eureka_gap_one`, `headline_gap_one`, `rounding_to_vertex`

Status note: Proved: exponent 2c1+6; the sign-decoder is sound on any trajectory once energy < 1/8; unsat instances keep energy >= 1/8 everywhere; sound + complete-within-T run => decider; decision => witness by self-reduction. OPEN: the final link to the class P needs the TM model (claim 003) and the YES premise (claim 032).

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

### CLAIM 038 — `proved`

Verbatim (first occurrence, sheet line 125):

````
Universal Dual-Base Logarithm $\mathcal{L}_{b,c}$ Complexity-Exponent Scaling Invariance $\frac{\mathcal{L}_{b,c}(T(N))}{\mathcal{L}_{b,c}(N)} = \frac{\ln T(N)}{\ln N} \le c$ (`projectC_thm8`–`projectC_thm12`)
````

Other occurrences (sheet lines): 371 (REPEAT:2), 663 (REPEAT:3)

Lean: `projectC_thm8_dual_base_log_polynomial_degree_ratio_invariance`, `logb_ratio_base_independent`, `degree_le_iff_logb_ratio_le`, `claim038_effective_degree_is_logb_N`, `projectC_thm9_convergent_exponent_uniform_finite_ceiling`, `projectC_thm12_master_foundation_capstone`

Status note: Proved: degree ratio is base-invariant, equals log_N(T), and T <= N^d iff ratio <= d.

### CLAIM 039 — `partlyProved`

Verbatim (first occurrence, sheet line 370):

````
Implements our exact ODE system from Part II (`projectC_thm2`–`projectC_thm5`) using cache-locked fixed-point integer phase registers (`x_phase[i] ∈ [-4096, +4096]`) and bounded Lagrange clause memory (`a_mem[m] ∈ [256, 16384]`), where time $t$ continuously integrates clause pressure until the sign-bit wave-front locks onto the satisfying assignment!
````

Lean: `rustPhaseUpdate`, `rustMemInflate`, `rustMemRelax`, `claim039_phase_register_range`, `claim039_memory_register_invariant`, `claim039_memory_dynamic_range`, `claim030_euler_orbit_bounded_forever`

Status note: Proved on the Lean model of the Rust update rules: phase in [-1024,1024] (inside [-4096,4096]); memory in [256,16384] for every increment and all steps; dynamic range 64 <= N^2 for N >= 8. OPEN: a proved correspondence between the integer scheme and the ODE (discretisation error).

### CLAIM 040 — `partlyProved`

Verbatim (first occurrence, sheet line 371):

````
$\alpha = M/N = 4.267$, right at the critical phase-transition ridge!
````

Lean: `claim040_first_moment_bound`, `claim040_satisfiable_fraction_bound`, `claim040_density_5_2_satisfiable_fraction_decays`, `claim040_planted_formula_satisfiable`, `claim040_planted_sample_space_card`, `Clause3.card_violated`

Status note: Proved for all n, m: #satisfiable <= 2^n (7n^3)^m of (8n^3)^m; at density 5.2 the satisfiable fraction decays like rho^t, rho = 32*7^26/8^26 < 1; planted instances are satisfiable and number (7n^3)^m. OPEN: the threshold value 4.267 itself. Receipt (Sonnet, rustc 1.97, 30 seeds, budget 20k): solved N=16:30/30, 24:28, 32:23, 48:24, 64:19, 96:18, 128:15.

## B. Unlabeled assertions in the sheet

| id | status | Lean | status note |
|---|---|---|---|
| 101 | `openMatter` | — | OPEN: the credences of Part I row 1 are probabilities, not yet a Lean proposition. |
| 102 | `openMatter` | `claim009_assignment_space_card` | OPEN: row 1 reasons cite barrier and lower-bound theorems not yet formalised here. |
| 103 | `partlyProved` | `claim007_xorsat_solution_count_is_power_of_two`, `claim007_xorsat_solutions_closed_under_triple_sum`, `claim007_3sat_solutions_not_closed_under_triple_sum` | Proved: the global algebraic structure of XOR-SAT (affine, 2^d solutions) that elimination exploits, and its absence for a 3-SAT clause. OPEN: existence or non-existence of a basis change that linearises 3-SAT. |
| 104 | `partlyProved` | `claim005_convergence_time_scales_inversely`, `claim019_satisfiable_iff_memory_quiescent_state_exists`, `claim019_exact_symmetric_trajectory` | Proved: any finite continuous convergence time can be rescaled to T/c for every c > 0 (so polynomial continuous time follows from convergence alone), and rest states exist iff satisfiable. OPEN: convergence itself for generic initial data (the trajectory x = 0 is an exact non-converging solution, so the statement concerns data off that set). |
| 105 | `partlyProved` | `claim019_memory_quiescent_state_decodes_to_solution`, `claim017_memory_dominance_forces_flip`, `claim019_unsat_instance_memory_never_rests` | Proved for all N, M: the only rest states are solutions; traps are destabilised by memory dominance. OPEN: reaching the solution manifold in polynomial continuous time. |
| 106 | `openMatter` | — | OPEN: row 4 credences (finite-N and asymptotic) are probabilities, not yet a Lean proposition. |
| 107 | `partlyProved` | `claim028_C1_and_C2_give_polynomial_total_cost`, `claim031_primal_field_jointly_lipschitz`, `projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound` | Proved: the IF direction (polynomial stiffness and convergence time => polynomial TM cost), and that stiffness IS polynomial under bounded memory. OPEN: the ONLY-IF direction. |
| 108 | `openMatter` | `claim029_exp_superpolynomial` | OPEN as a general statement about all existing attempts; proved here: exponential memory growth is super-polynomial. |
| 109 | `openMatter` | — | OPEN here: the BSD repository material (synergy theorems) is not in this repository; nothing to check yet. |
| 110 | `receipt` | — | Receipt: Track 2 executed. Lean file compiles (v4.36.0, Mathlib v4.36.0); Rust block compiles and runs. |
| 111 | `openMatter` | — | OPEN: predictive-accuracy figures; no data in this repository yet. |
| 112 | `openMatter` | — | OPEN: references to material outside this repository (receipt rust-ok:32, Constitution section III). |
| 113 | `proved` | `projectC_thm12_master_foundation_capstone`, `projectC_thm7_bare_metal_swar_64bit_register_parallel_divisor` | Proved: all 12 sheet theorems are in this file, sorry-free, axiom audit passed. Receipt (Sonnet): 11 compile verbatim on Lean 4.36; theorem 7's tactic line was replaced (statement unchanged). |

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
| 403 | `proved` | `eureka_gap_one`, `headline_gap_one` | EUREKA 28.4/28.6: for distinct-variable 3-CNF, satisfiable <=> energy < 1 SOMEWHERE in the box (the gap is ONE; Fable's 1/8 gap is the general-clause version). |
| 404 | `proved` | `eureka_repeated_variable_counterexample` | EUREKA 28.7: distinctness is necessary: (x v x v x)(~x v ~x v ~x) is unsatisfiable on every vertex yet has energy 1/4 < 1 at the origin. |
| 405 | `proved` | `eureka_box_min_at_vertex` | EUREKA 28.5: the minimum of the continuous energy over the whole box is attained at a Boolean vertex, i.e. continuous box-minimisation of this cubic = MAX-3-SAT (distinct clauses). |
| 406 | `proved` | `flowStep_fixes_solution_vertex`, `ClauseSystem.flowStep_inBox`, `ClauseSystem.flowStateFrom_inBox`, `clampBox_inBox`, `clampBox_of_inBox` | EUREKA 28.8: every satisfying vertex is a fixed point of the clamped Euler step for all memory states a >= 0 and steps h >= 0; the orbit stays in the box. |
| 407 | `proved` | `flow_conjecture_implies_bounded_horizon_criterion`, `open_matter_032_flow_polynomial_convergence` | EUREKA 28.9 (CONDITIONAL, proved): if the (measure-form) flow conjecture holds then SAT of distinct 3-CNF <=> some start's flow gets below energy 1 within the polynomial horizon. The conjecture itself is the OPEN MATTER named here (carries sorry). |
| 408 | `refuted` | `flow_origin_start_conjecture_false`, `flowState_origin_stuck`, `flowState_origin_energy_constant`, `force_at_origin_of_balanced`, `balancedF_satisfiable`, `balancedF_distinct`, `balancedF_balanced` | EUREKA 28.15-28.16: Sonnet's own FIRST encoding of CLAIM 032 (flow from the origin) is REFUTED in Lean: for balanced formulas the origin is a rest point, so E = M/8 forever; the explicit satisfiable distinct formula balancedF (6 vars, 8 clauses) never gets below energy 1 for any parameters. The open matter 032 is restated over generic starts. |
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
| 513 | `openMatter` | `open_matter_033_flow_convergence_implies_PequalsNP`, `PequalsNP` | OPEN MATTER 033 as a formal statement: FlowPolynomialConvergence -> PequalsNP. Carries sorry; proof or disproof pending (needs a TM simulating the flow at polynomial precision and a derandomised start). |

---
Signed: Fable · 2026-11-25T01:07:42Z
