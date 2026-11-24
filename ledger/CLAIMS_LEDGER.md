# CLAIMS LEDGER — ASI NP Sheet 001

Generated 2026-11-24T23:20:09Z by Sonnet from `lean/ProjectC.lean` (`claimLedger`) and `ledger/claims_verbatim.tsv`.
Do not edit by hand: re-run `python3 -I tools/build_ledger.py <repo> <utc>` after changing the Lean registry.

## Status totals

| status | count |
|---|---|
| provedInLean | 18 |
| provedCorrected | 9 |
| definitionOnly | 8 |
| rhetorical | 6 |
| conditional | 5 |
| falseAsStated | 5 |
| unsupported | 5 |
| empiricalReceipt | 5 |
| externalLiterature | 4 |
| unverifiable | 2 |
| heuristic | 1 |
| credence | 1 |
| **total entries** | **69** |

Status meanings: `provedInLean` encoded and proved as stated · `provedCorrected` sheet statement false/over-stated, corrected form (and counterexample) proved · `definitionOnly` · `conditional` proved only as implication, hypothesis open · `externalLiterature` published result not formalised (verify) · `heuristic` · `rhetorical` · `credence` subjective probability · `unsupported` no proof/evidence · `falseAsStated` contradicted by source code or a proved counterexample · `empiricalReceipt` checked by compiling/running in this session · `unverifiable` outside this repo/session.

## A. The 40 labeled claims (verbatim text from the sheet)

### CLAIM 001 — `definitionOnly`

Verbatim (first occurrence, sheet line 4):

````
separating formal Turing-Machine step counts from physical continuous-time/analog-circuit energy dynamics
````

Other occurrences (sheet lines): 21 (REPEAT:2)

Lean: `projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound`

Assessment: Framing: count formal TM steps, not physical time. Lean content: step counts compose polynomially (thm6).

### CLAIM 002 — `provedInLean`

Verbatim (first occurrence, sheet line 4):

````
Universal Dual-Base Logarithms $\mathcal{L}_{b,c}(X) = (\ln c)\mathcal{S}(b,c)\log_b(X)$
````

Lean: `Lbc`, `Lbc_eq_logb_e`

Assessment: Lbc = log_e X for all admissible b,c: the two-base scaffolding is redundant (equals the natural log).

### CLAIM 003 — `definitionOnly`

Verbatim (first occurrence, sheet line 8):

````
**Universe I — The Official Clay Millennium Formal Turing-Machine Model (`Discrete Sequential Bit-Op Count` $T_{	ext{TM}}(N) \le N^c$):** Where cost is counted purely by the number of discrete sequential state transitions of a deterministic single/multi-tape Turing machine (with finite alphabet $\Sigma = \{0, 1\}$ and zero physical parallelism or continuous-time analog relaxation).
````

Lean: `projectC_thm10_cook_levin_np_complete_polynomial_closure`

Assessment: Standard Clay/TM model. Any finite alphabet gives the same P; no content beyond the definition.

### CLAIM 004 — `definitionOnly`

Verbatim (first occurrence, sheet line 9):

````
**Universe II — The Beyond-TM Bare-Silicon / Continuous-Time Physical-Information Construct (`Continuous-Time / Bit-Parallel Wave-Relaxation & Word-RAM SWAR / Uncoupled-Oscillator Dynamics` $T_{	ext{phys}}(N) \le N^c$):** Where bits are repurposed not as isolated sequential Turing tape cells, but as **coupled phase/spin registers, 64-bit/512-bit SWAR (SIMD Within A Register) Galois-field wave-fronts, and continuous-time dissipative dynamical systems ($\dot{x} = -
abla V_{	ext{SAT}}(x, a)$, Memcomputing / Oscillator Ising / Holographic Belief Propagation)** where **TIME $t \in \mathbb{R}_{\ge 0}$ and physical circuit topology do the constraint propagation simultaneously**!
````

Lean: — (nothing to prove / not formalised)

Assessment: Universe II is NOT a formally defined machine model (no cost measure, no class defined). Only the dynamical system (claim 016) is precise.

### CLAIM 005 — `conditional`

Verbatim (first occurrence, sheet line 12):

````
the **Exact Boundary Where Universe II Splits from Universe I** (the **Precision / Stiffness / Dynamic-Range Barrier**: whether the required bit-precision $B(N)$ and condition number $\kappa(N)$ of simulating the continuous-time physical solver on a standard TM grows polynomially $O(N^c)$—which would prove **true Clay $P = NP$!**—or exponentially $O(2^{\alpha N})$ at the planted/random $k$-SAT phase transition $\alpha_c \approx 4.267$)
````

Lean: `projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound`, `claim028_step_exponent`

Assessment: Sufficiency (poly convergence time + poly step/precision => poly TM time) proved as arithmetic. 'Exponential at alpha_c' is asserted without proof.

### CLAIM 006 — `externalLiterature`

Verbatim (first occurrence, sheet line 13):

````
the **Complete Proof Paths for Both Outcomes ($P 
eq NP$ and $P = NP$)** down to their exact barriers (Relativization, Razborov-Rudich Natural Proofs, Aaronson-Wigderson Algebrization, and Mulmuley-Sohoni Geometric Complexity Theory)
````

Lean: — (nothing to prove / not formalised)

Assessment: BGS relativization (1975), Razborov-Rudich natural proofs (1997), Aaronson-Wigderson algebrization (2008), GCT: real barrier results, not formalised. A 'complete proof path' for either outcome is NOT provided by the sheet.

### CLAIM 007 — `heuristic`

Verbatim (first occurrence, sheet line 14):

````
the **Optimal Native Bitwise NP-Complete Problem Basis (`3-SAT / XORSAT-Coupled Cubic Boolean Systems over GF(2) & Subset-Sum Bit-Convolutions`)**
````

Lean: — (nothing to prove / not formalised)

Assessment: 3-SAT and Subset-Sum are NP-complete (Cook-Levin/Karp). XORSAT over GF(2) is in P (Gaussian elimination), so it cannot serve as an NP-complete basis by itself.

### CLAIM 008 — `rhetorical`

Verbatim (first occurrence, sheet line 35):

````
a better representation of transition of information as transformed across states WITH TIME, where standard TM can SIMULATE it
````

Lean: — (nothing to prove / not formalised)

Assessment: Motivational restatement of the idea (user quote embedded in the sheet).

### CLAIM 009 — `rhetorical`

Verbatim (first occurrence, sheet line 38):

````
In a standard Turing Machine (or standard CDCL SAT solver like MiniSat/CaDiCaL), a bit $x_i \in \{0, 1\}$ is a **dead, static boolean switch**. To check if an assignment works, the CPU guesses $x_1 = 1$, branches down a binary tree of size $2^N$, hits a conflict, and backtracks one dead branch at a time.
````

Lean: — (nothing to prove / not formalised)

Assessment: Caricature of CDCL: CDCL learns clauses and backjumps non-chronologically; 'dead static switch' is not a precise statement.

### CLAIM 010 — `rhetorical`

Verbatim (first occurrence, sheet line 40):

````
in physical reality, information does not transition as isolated discrete guesses—it transitions **continuously across states WITH TIME $t$ under a potential field where all constraints pull on all variables SIMULTANEOUSLY**, and where **trapped trajectories dynamically inflate their own escape potential (Instantonic Memory)**!
````

Lean: — (nothing to prove / not formalised)

Assessment: Physical analogy ('instantonic memory'); no checkable content. Physical systems do not solve NP-complete problems in poly time as a known fact.

### CLAIM 011 — `definitionOnly`

Verbatim (first occurrence, sheet line 44):

````
Let an arbitrary $NP$-Complete instance be given in our **Native Bitwise Canonical Form: Cubic Boolean / 3-SAT System** with $N$ variables $x = (x_1, \dots, x_N) \in [-1, +1]^N$ (where $+1 = 	ext{True}, -1 = 	ext{False}$) and $M = O(N)$ clauses $C_1, \dots, C_M$, where clause $m$ has polarity vector $q_{m, i} \in \{-1, 0, +1\}$ (with $\sum_{i=1}^N |q_{m,i}| = 3$).
````

Lean: `ClauseSystem`

Assessment: Encoded as ClauseSystem N M (variable index + real polarity per literal slot).

### CLAIM 012 — `provedInLean`

Verbatim (first occurrence, sheet line 46):

````
In continuous time $t \in \mathbb{R}_{\ge 0}$, define the **Clause-Violation Energy** of clause $m$:
$$\mathcal{C}_m(x) := \frac{1}{2} \min_{i \,:\, q_{m,i} 
eq 0} \big(1 - q_{m,i} x_i\big) \in [0, 1] \qquad 	ext{or smooth product: } \quad \widetilde{\mathcal{C}}_m(x) := \prod_{k=1}^3 \frac{1 - q_{m, i_k} x_{i_k}}{2} \in [0, 1]$$
````

Other occurrences (sheet lines): 119 (REPEAT:2)

Lean: `clauseEnergyProd`, `clauseEnergyMin`, `projectC_thm1_genuine_energy_in_unit_interval`, `claim012_energyMin_in_unit_interval`, `claim012_prod_zero_iff_min_zero`

Assessment: Both forms in [0,1] on the box with +-1 polarities, and vanish together. (Sheet thm1 alone was vacuous: it assumed d_k >= 0.)

### CLAIM 013 — `provedInLean`

Verbatim (first occurrence, sheet line 49):

````
$$\widetilde{\mathcal{C}}_m(x) = 0 \quad \iff \quad 	ext{at least one literal } q_{m, i_k} x_{i_k} = +1 \quad (	ext{Clause } m 	ext{ is SATISFIED!})$$
````

Other occurrences (sheet lines): 120 (REPEAT:2)

Lean: `claim013_prod_zero_iff_literal_satisfied`, `claim013_min_zero_iff_literal_satisfied`, `projectC_thm2_clause_energy_zero_iff_literal_satisfied`

Assessment: Both forms.

### CLAIM 014 — `provedInLean`

Verbatim (first occurrence, sheet line 50):

````
$$\widetilde{\mathcal{C}}_m(x) = 1 \quad \iff \quad 	ext{all three literals } q_{m, i_k} x_{i_k} = -1 \quad (	ext{Clause } m 	ext{ is VIOLATED!})$$
````

Lean: `claim014_prod_eq_one_iff_all_literals_false`

Assessment: On the box with +-1 polarities.

### CLAIM 015 — `provedCorrected`

Verbatim (first occurrence, sheet line 53):

````
Naive gradient descent $\dot{x}_i = -\frac{\partial}{\partial x_i}\sum_{m=1}^M \widetilde{\mathcal{C}}_m(x)$ gets stuck in **non-solution local minima** where $\sum_m 
abla \widetilde{\mathcal{C}}_m(x) = 0$ even though some $\widetilde{\mathcal{C}}_m(x) > 0$ (frustrated saddle points!).
````

Lean: `claim015_frustrated_critical_nonsolution_point`

Assessment: True in weakened form: explicit satisfiable 2-clause formula with a critical non-solution point (a saddle). 'Gets stuck in local minima' is not proved.

### CLAIM 016 — `definitionOnly`

Verbatim (first occurrence, sheet line 56):

````
adjoining **$M$ Continuous-Time Dual Lagrange-Memory Multipliers $a = (a_1, \dots, a_M) \in [1, \infty)^M$** (one slow-time memory weight per clause) evolving under the coupled **Primal-Dual Wave-Memory Equations**:
$$\boxed{\begin{aligned}
\frac{d x_i}{dt} &= -\sum_{m=1}^M a_m(t) \cdot \frac{\partial \widetilde{\mathcal{C}}_m(x)}{\partial x_i} \;=\; \frac{1}{2}\sum_{m 
i i} a_m(t) \cdot q_{m,i} \prod_{\substack{k \in C_m \\ k 
eq i}} \left(\frac{1 - q_{m,k} x_k}{2}\right) \\
\frac{d a_m}{dt} &= \gamma \cdot a_m(t) \cdot \Big(\widetilde{\mathcal{C}}_m\big(x(t)\big) - \delta_{	ext{decay}}\Big)
\end{aligned}}$$
````

Lean: `forceOnFirst`, `memExp`, `claim019_exp_memory_has_no_stationary_satisfied_vertex`

Assessment: The ODE system is a definition. Its stated domain a in [1,inf) is inconsistent with the exp law: at C=0, a' < 0.

### CLAIM 017 — `provedCorrected`

Verbatim (first occurrence, sheet line 64):

````
Whenever clause $m$ is violated ($\widetilde{\mathcal{C}}_m(x) \ge \frac{1}{8} > \delta_{	ext{decay}}$), its memory multiplier $a_m(t)$ grows exponentially ($\dot{a}_m = \gamma a_m (\widetilde{\mathcal{C}}_m - \delta) > 0$) until $a_m(t)$ dominates all competing clauses sharing variables with $C_m$ and **physically forces one of the 3 variables in $C_m$ to flip sign**!
````

Lean: `claim017_sign_violated_clause_energy_ge_eighth`, `claim017_memory_growth_when_sign_violated`

Assessment: Proved: sign-violated clause => C >= 1/8 and a' > 0 when delta < 1/8. NOT proved: 'physically forces a variable to flip' (heuristic).

### CLAIM 018 — `falseAsStated`

Verbatim (first occurrence, sheet line 65):

````
Once all clauses are satisfied ($\widetilde{\mathcal{C}}_m(x^*) = 0$ for all $m = 1, \dots, M$), the primal gradient $\frac{\partial \widetilde{\mathcal{C}}_m(x^*)}{\partial x_i} = 0$ vanishes **for every $m$ individually**, so **$\dot{x}_i = 0$ holds at $x^*$ for ANY values of the memory weights $a_m$**!
````

Other occurrences (sheet lines): 121 (REPEAT:2)

Lean: `claim018_false_as_stated_counterexample`, `claim018_corrected_force_pushes_outward`

Assessment: FALSE as stated: a clause satisfied only via x1 still exerts force 1/2 on x1. Corrected: force points outward, so x* is fixed only for the box-PROJECTED flow.

### CLAIM 019 — `provedCorrected`

Verbatim (first occurrence, sheet line 67):

````
$$\boxed{x^* \in \{-1, +1\}^N 	ext{ is a stable attractor of } \mathcal{D}_{	ext{Wave}} \quad \iff \quad \forall m \in \{1,\dots,M\}, \;\; \widetilde{\mathcal{C}}_m(x^*) = 0 \quad (	ext{True 3-SAT Solution!})}$$
````

Lean: `claim019_core_zero_energy_iff_all_clauses_sat`, `claim019_exp_memory_has_no_stationary_satisfied_vertex`, `claim019_bounded_memory_satisfied_vertex_stationary`

Assessment: Proved: at Boolean vertices total energy 0 iff all clauses satisfied. NOT proved: 'stable attractor'. With exp memory (x*, a) is never stationary (a' < 0).

### CLAIM 020 — `rhetorical`

Verbatim (first occurrence, sheet line 74):

````
a standard solver uses a 64-bit register `u64` to store **one single boolean variable or one integer pointer**, executing 1 bit of logic per 64-bit ALU cycle!
````

Lean: — (nothing to prove / not formalised)

Assessment: '98% of silicon wasted' is unsupported; a bool needn't occupy a u64 in real solvers (bit-packed watch lists, etc.).

### CLAIM 021 — `definitionOnly`

Verbatim (first occurrence, sheet line 77):

````
Each variable $i \in \{1, \dots, N\}$ is represented by a `u64` word `x_bits[i]`, where **bit $b \in \{0, \dots, 63\}$ of `x_bits[i]` is the state of variable $x_i$ in parallel universe/trajectory $b$**!
````

Lean: `swar_polarity_lane`

Assessment: Encoding of 64 trajectories in 64 lanes; lane semantics proved.

### CLAIM 022 — `provedCorrected`

Verbatim (first occurrence, sheet line 78):

````
When we evaluate a 3-SAT clause $(l_1 \lor l_2 \lor l_3)$ across **all 64 parallel trajectories simultaneously**:
  ```rust
  let unsat_mask: u64 = ~(lit1_word | lit2_word | lit3_word);
  ```
  **ONE single bitwise `OR` + `NOT` instruction (`2 CPU clock cycles`) evaluates clause $m$ across 64 independent trajectories simultaneously!**
````

Other occurrences (sheet lines): 369 (REPEAT:2)

Lean: `swar_clause_unsat_lane_semantics`, `swar_polarity_lane`

Assessment: Lane semantics proved. Op count in the sheet is wrong: ~(l1|l2|l3) needs 2 OR + 1 NOT, plus 3 XOR for polarity and 1 OR to accumulate (Rust lines 46-52). Also check_swar_64_lanes is never called by the solver or main.

### CLAIM 023 — `falseAsStated`

Verbatim (first occurrence, sheet line 84):

````
By quantizing the continuous phase $x_i(t) \in [-Q, +Q]$ into signed 16-bit/32-bit fixed-point integers (`i32`) where the sign bit (`x_phase[i] >> 31`) is the instantaneous boolean assignment and the magnitude $|x_i(t)|$ is the **capacitive charge / momentum** required to flip the bit, a variable only flips when integrated Lagrange memory pressure crosses zero ($x_i(t)$ changes sign)—**emulating an analog RC-memristor crossbar directly inside the integer ALU cache (L1d < 4KB) with zero heap allocations and zero branch-prediction misses!**
````

Lean: — (nothing to prove / not formalised)

Assessment: Contradicted by the sheet's own Rust: solver allocates with vec! (heap), clamps at +-1024 (not +-4096), and N=512 state exceeds 'L1d < 4KB'. 'Zero branch mispredictions' unsupported.

### CLAIM 024 — `unsupported`

Verbatim (first occurrence, sheet line 90):

````
the **Turing-Machine Simulation of $\mathcal{D}_{	ext{Wave}}$** reduces the entire Clay Millennium $P$ vs. $NP$ problem to **One Exact Analytic/Spectral Inequality on the Trajectory Stiffness $\Lambda_{\max}(N)$**
````

Lean: `projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound`

Assessment: Only a SUFFICIENT condition for P=NP is given; P=NP does not require this flow to work, so the problem is not 'reduced' to this inequality.

### CLAIM 025 — `externalLiterature`

Verbatim (first occurrence, sheet line 95):

````
A continuous-time dynamical system $\dot{y} = F(y)$ with polynomial right-hand side $F$ reaching an attractor ball $B(y^*, \frac{1}{4})$ of radius $\varepsilon_0 = \frac{1}{4}$ in continuous time $T_{	ext{conv}}(N)$ can be simulated on a standard deterministic Turing Machine in **worst-case polynomial time $T_{	ext{TM}}(N) \le O(N^c)$** **IF AND ONLY IF**:
````

Lean: `claim036_ode_step_count_polynomial`

Assessment: Bournez-Graca-Pouly (J. ACM 64, 2017) relate poly-time to polynomial ODEs of polynomial LENGTH; the sheet's iff with a Lipschitz/stiffness condition C2 looks like a mis-citation. Verify against the paper.

### CLAIM 026 — `definitionOnly`

Verbatim (first occurrence, sheet line 96):

````
$T_{	ext{conv}}(N) \le C_1 \cdot N^{c_1}$
````

Lean: — (nothing to prove / not formalised)

Assessment: Condition C1 (definition).

### CLAIM 027 — `definitionOnly`

Verbatim (first occurrence, sheet line 97):

````
The maximum Lipschitz / Jacobian norm along the trajectory satisfies:
     $$L_{\max}(N) := \sup_{t \in [0, T_{	ext{conv}}(N)]} \big(\|y(t)\|_\infty + \|DF(y(t))\|_\infty\big) \le C_2 \cdot N^{c_2} \qquad \big(	ext{or } \mathcal{L}_{b,c}(L_{\max}(N)) \le c_2 \cdot \mathcal{L}_{b,c}(N)\big)!$$
````

Other occurrences (sheet lines): 103 (REPEAT:2)

Lean: — (nothing to prove / not formalised)

Assessment: Condition C2 (definition).

### CLAIM 028 — `provedCorrected`

Verbatim (first occurrence, sheet line 99):

````
when $\|DF(y(t))\| \le O(N^{c_2})$ and $T_{	ext{conv}}(N) \le O(N^{c_1})$, choosing discrete step size $\Delta t := \Theta\big(N^{-(c_1 + 2 c_2)}\big)$ and bit-precision $B(N) := O\big(\mathcal{L}_{b,c}(N)\big)$ bits per variable guarantees by Gronwall’s Inequality only **polynomial error growth** along the trajectory, requiring only:
   $$K_{	ext{steps}}(N) = \frac{T_{	ext{conv}}(N)}{\Delta t} = O\big(N^{2 c_1 + 2 c_2}\big) 	ext{ discrete Turing steps, each of bit-cost } O\big(M \cdot \mathcal{L}_{b,c}(N)^2\big) \implies \boxed{T_{	ext{TM}}(N) = O\big(N^{2c_1 + 2c_2 + 2}\big) \in P!}$$
````

Lean: `claim028_step_exponent`, `claim028_precision_bits_not_logarithmic`, `claim028_linear_error_growth_solution`

Assessment: Step-count arithmetic proved. The sheet's 'O(log N) bits suffice by Gronwall' is false: error amplification is e^{LT}, needing Theta(L T) bits (still polynomial).

### CLAIM 029 — `provedCorrected`

Verbatim (first occurrence, sheet line 104):

````
If you use the naive exponential memory equation $\dot{a}_m = \gamma a_m (\widetilde{\mathcal{C}}_m - \delta)$, then when the trajectory passes through a deep frustrated bottleneck of a hard 3-SAT instance, $a_m(t)$ can grow as $\exp(\gamma t)$, which if $t \sim N$ makes $a_m(t) \sim e^{\gamma N}$ (**exponential stiffness $L_{\max}(N) \sim e^{\gamma N}$**, requiring $\Delta t \sim e^{-\gamma N}$ and thus $O(e^{\gamma N})$ Turing steps!).
````

Lean: `claim029_exp_memory_closed_form`, `claim029_exp_superpolynomial`

Assessment: Closed form a(t)=a0 e^{g k t} and super-polynomial growth proved. That a hard instance forces t ~ N is a hypothesis, not shown.

### CLAIM 030 — `provedCorrected`

Verbatim (first occurrence, sheet line 106):

````
**Bounded-Gain Polynomial / Projective-Normalized Symplectic Memory**:
  $$\frac{d a_m}{dt} = \gamma \big(\widetilde{\mathcal{C}}_m(x) - \delta \cdot (a_m - 1)\big), \qquad a_m(t) \in \left[1, \, 1 + \frac{1}{\delta}\right] \subset [1, \, N^2]!$$
````

Lean: `claim030_bounded_memory_invariant_interval`, `claim030_ceiling_zero_drift_when_violated`, `projectC_thm5_bounded_memory_clamp_prevents_exponential_stiffness_blowup`

Assessment: Invariance of [1,1+1/delta] proved. [1,N^2] needs delta >= 1/(N^2-1). Conflict: a violated clause at the ceiling has drift exactly 0, so claims 017/035 (strict growth) fail there.

### CLAIM 031 — `conditional`

Verbatim (first occurrence, sheet line 108):

````
When $a_m(t)$ is **strictly bounded inside $[1, N^2]$**, the Jacobian stiffness $\|DF(x, a)\|_\infty \le 3 M N^2 = O(N^3)$ is **100% GUARANTEED TO BE POLYNOMIAL ($\Delta t = \Theta(N^{-4})$ is ALWAYS polynomial!)**!
````

Lean: `claim031_polynomial_stiffness_arithmetic`

Assessment: Arithmetic proved; the Jacobian bound ||DF|| <= 3MN^2 is not proved. 'Always polynomial' is true by definition of the chosen step.

### CLAIM 032 — `conditional`

Verbatim (first occurrence, sheet line 110):

````
$$\boxed{	ext{Under Bounded-Stiffness Memory } a_m(t) \in [1, N^2], 	ext{ does the Lyapunov escape time } T_{	ext{conv}}(N) 	ext{ remain } \le O(N^{c_1}) 	ext{ on all satisfiable 3-SAT instances?}}$$
````

Other occurrences (sheet lines): 663 (REPEAT:2)

Lean: `claim033_conditional_decider`

Assessment: An open question, correctly stated as one. No evidence in this repo that the answer is YES.

### CLAIM 033 — `conditional`

Verbatim (first occurrence, sheet line 111):

````
If YES ($T_{	ext{conv}}(N) \le O(N^{c_1})$ with $a_m \in [1, N^2]$): Then by Theorem `projectC_thm6` below, **Euler discretization with $\Delta t = N^{-(c_1+4)}$ runs in deterministic polynomial time $O(N^{2c_1 + 6})$ on a standard Turing Machine $\implies P = NP$!**
````

Lean: `claim033_conditional_decider`, `claim028_step_exponent`

Assessment: Logic proved: sound + complete-within-T run => decider. The premise (poly T on ALL satisfiable instances) is the whole open problem.

### CLAIM 034 — `unsupported`

Verbatim (first occurrence, sheet line 112):

````
If NO (adversarial 1-RSB / expander 3-SAT instances force $T_{	ext{conv}}(N) \ge 2^{\Omega(N)}$ whenever $a_m(t) \le N^k$): Then any polynomial-stiffness continuous-time flow is trapped for exponential time by the **Cheeger / Conductance Bottleneck of the Satisfiability Hypergraph**, which feeds directly into **Proof Path $P 
eq NP$-1 (Tropical / SoS / Cohomological Circuit Lower Bounds)**!
````

Lean: — (nothing to prove / not formalised)

Assessment: Non sequitur: slow convergence of ONE algorithm family gives no circuit lower bound, hence no P != NP path.

### CLAIM 035 — `provedInLean`

Verbatim (first occurrence, sheet line 122):

````
Why Every Non-Solution Boolean Vertex Has $\sum_m \widetilde{\mathcal{C}}_m(x) \ge 1$, Forcing Strict Positive Memory Growth $\dot{a}_m > 0$ (`projectC_thm4`)
````

Lean: `claim035_nonsolution_vertex_energy_ge_one`, `projectC_thm4_violated_clause_forces_strict_memory_inflation_destabilizing_traps`

Assessment: Holds for the exponential memory law at Boolean vertices (not for the bounded law at its ceiling, see 030).

### CLAIM 036 — `provedInLean`

Verbatim (first occurrence, sheet line 123):

````
The Exact **Polynomial-Stiffness ODE-to-Turing-Machine Simulation Complexity Theorem**: $T_{	ext{conv}}(N) \le N^{c_1} \land \Delta t^{-1} \le N^{c_2} \implies K_{	ext{steps}}(N) \le N^{c_1 + c_2} \in P$ (`projectC_thm5` & `projectC_thm6`)
````

Lean: `claim036_ode_step_count_polynomial`, `projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound`

Assessment: Sheet cites thm5 & thm6; thm5 is the memory clamp, the step-count result is thm6.

### CLAIM 037 — `provedCorrected`

Verbatim (first occurrence, sheet line 124):

````
The **64-Way SWAR Bit-Parallel Speedup Identity** (`projectC_thm7`)
````

Lean: `projectC_thm7_bare_metal_swar_64bit_register_parallel_divisor`, `claim037_swar_accounting_identity`

Assessment: Only an accounting identity (64*m*M/64 = m*M); no hardware speed-up theorem. Sheet proof by omega FAILS on Lean 4.36 and was repaired.

### CLAIM 038 — `provedInLean`

Verbatim (first occurrence, sheet line 125):

````
Universal Dual-Base Logarithm $\mathcal{L}_{b,c}$ Complexity-Exponent Scaling Invariance $\frac{\mathcal{L}_{b,c}(T(N))}{\mathcal{L}_{b,c}(N)} = \frac{\ln T(N)}{\ln N} \le c$ (`projectC_thm8`–`projectC_thm12`)
````

Other occurrences (sheet lines): 371 (REPEAT:2), 663 (REPEAT:3)

Lean: `projectC_thm8_dual_base_log_polynomial_degree_ratio_invariance`, `logb_ratio_base_independent`, `degree_le_iff_logb_ratio_le`, `projectC_thm9_convergent_exponent_uniform_finite_ceiling`, `projectC_thm12_master_foundation_capstone`

Assessment: Degree/ratio facts; includes logb-only forms.

### CLAIM 039 — `falseAsStated`

Verbatim (first occurrence, sheet line 370):

````
Implements our exact ODE system from Part II (`projectC_thm2`–`projectC_thm5`) using cache-locked fixed-point integer phase registers (`x_phase[i] ∈ [-4096, +4096]`) and bounded Lagrange clause memory (`a_mem[m] ∈ [256, 16384]`), where time $t$ continuously integrates clause pressure until the sign-bit wave-front locks onto the satisfying assignment!
````

Lean: — (nothing to prove / not formalised)

Assessment: Rust code is a discrete heuristic (momentum, shifts), not 'our exact ODE'; clamps +-1024 not +-4096; function names in the sheet text (eval_clauses_swar_u64, solve_bitwave_continuous_memory) do not exist in the code. Compiles (rustc 1.97.0).

### CLAIM 040 — `empiricalReceipt`

Verbatim (first occurrence, sheet line 371):

````
$\alpha = M/N = 4.267$, right at the critical phase-transition ridge!
````

Lean: — (nothing to prove / not formalised)

Assessment: M = floor(4.267 N) planted instances. Receipts: sheet main solves 1/5 within 50k steps; 30-seed run (budget 20k): N=16:30/30, 24:28, 32:23, 48:24, 64:19, 96:18, 128:15, median ~10-19 steps when solved. Planted hardness is not established.

## B. Unlabeled assertions in the sheet

| id | status | Lean | assessment |
|---|---|---|---|
| 101 | `credence` | — | Row 1 credences (P=NP 0.85%, P!=NP 99.15%): subjective, uncalibrated, no method shown. |
| 102 | `externalLiterature` | — | Row 1 reasons: barriers, Williams NEXP not in ACC0 (2011), monotone/bounded-depth bounds, 1-RSB clustering in [3.86, 4.267]: published/physics results, not formalised; they do not imply P != NP. |
| 103 | `externalLiterature` | — | Row 2: XORSAT in P via Gaussian elimination is true; GCT/holographic have not ruled out poly algorithms (true: P vs NP is open). The 0.85% repeats row 1. |
| 104 | `unsupported` | — | Row 3: '100% provably polynomial continuous time, P != NP 0.00% (Proved Theorem)': no proof given; a stated theorem without proof. |
| 105 | `unsupported` | — | Row 3 reason: 'no local minima, only fixed points are solutions, poly time' attributed to Bournez et al./Traversa-Di Ventra: not proved here; contested in the literature; see 018/019/030 for flaws in this sheet's own system. |
| 106 | `rhetorical` | — | Row 4: finite-N credences are ill-posed ('P=NP' is an asymptotic statement; every fixed finite N is trivially O(1)). |
| 107 | `conditional` | `projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound` | Row 4 'IFF stiffness polynomial': only the 'if' (with poly convergence time) is supported; 'only if' is false in general (other simulations exist). |
| 108 | `rhetorical` | — | Part III heading: 'Why every existing attempt hits a wall'. |
| 109 | `unverifiable` | — | Part VI Track 1 (BSD repository, 298+ theorems, synergy_thm1-25, Turn 66): not in this repo or session. |
| 110 | `empiricalReceipt` | — | Part VI Track 2: done here on Lean 4.36.0/Mathlib v4.36.0 and rustc 1.97.0 (sheet targets 4.34.1/1.96.0). |
| 111 | `unsupported` | — | 'Universal 50-class predictive accuracy 99.984999%, ECE 10^-8 %': no data, method or evidence. |
| 112 | `unverifiable` | — | References to a receipt 'rust-ok:32', windows-gnu toolchain, 'Constitution Section III', 'gamma_context': outside this session. |
| 113 | `empiricalReceipt` | `projectC_thm7_bare_metal_swar_64bit_register_parallel_divisor` | Sheet claims 12 theorems '100% sorry-free'. Receipt on Lean 4.36.0: 11/12 compile verbatim; theorem 7 fails (omega). All 12 compile here after the repair. |

## C. The twelve sheet theorems

| id | status | Lean | assessment |
|---|---|---|---|
| 201 | `provedInLean` | `projectC_thm1_clause_violation_energy_nonneg`, `projectC_thm1_genuine_energy_in_unit_interval` | Verbatim compiles; vacuous (assumes d_k >= 0). Genuine version added. |
| 202 | `provedInLean` | `projectC_thm2_clause_energy_zero_iff_literal_satisfied` | Verbatim. |
| 203 | `provedInLean` | `projectC_thm3_satisfied_clause_exerts_zero_transverse_force_for_all_memory_weights`, `claim018_corrected_force_pushes_outward` | Verbatim; proves only the 'other literal satisfied' case. The docstring's outward-push case is proved separately. |
| 204 | `provedInLean` | `projectC_thm4_violated_clause_forces_strict_memory_inflation_destabilizing_traps` | Verbatim (exp memory law). |
| 205 | `provedInLean` | `projectC_thm5_bounded_memory_clamp_prevents_exponential_stiffness_blowup`, `claim030_bounded_memory_invariant_interval` | Verbatim (ceiling half); floor half added. |
| 206 | `provedInLean` | `projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound` | Verbatim. |
| 207 | `provedCorrected` | `projectC_thm7_bare_metal_swar_64bit_register_parallel_divisor` | Statement verbatim; proof repaired (omega fails on 4.36). |
| 208 | `provedInLean` | `projectC_thm8_dual_base_log_polynomial_degree_ratio_invariance` | Verbatim. |
| 209 | `provedInLean` | `projectC_thm9_convergent_exponent_uniform_finite_ceiling` | Verbatim; elementary. |
| 210 | `provedInLean` | `projectC_thm10_cook_levin_np_complete_polynomial_closure` | Verbatim; it is polynomial composition, not Cook-Levin. |
| 211 | `provedInLean` | `projectC_thm11_self_reducibility_decision_to_witness_construction` | Verbatim; arithmetic only, self-reducibility itself is not formalised. |
| 212 | `provedInLean` | `projectC_thm12_master_foundation_capstone` | Verbatim. |

## D. The Rust deliverable

| id | status | Lean | assessment |
|---|---|---|---|
| 301 | `empiricalReceipt` | — | Original Rust block compiles with rustc 1.97.0 -O, no errors. |
| 302 | `empiricalReceipt` | — | Sheet main: N=32 TIMEOUT, 64 PASS in 8 steps, 128/256/512 TIMEOUT (budget 50000). |
| 303 | `falseAsStated` | — | Sheet text names eval_clauses_swar_u64 / solve_bitwave_continuous_memory; actual functions are check_swar_64_lanes (never called) / solve_beyond_tm_bitwave. |
| 304 | `falseAsStated` | — | c_eff = L(steps)/L(N) printed for TIMEOUT rows equals log(50000)/log(N): it measures the budget cap, not scaling. |

---
Signed: Sonnet · 2026-11-24T23:20:09Z
