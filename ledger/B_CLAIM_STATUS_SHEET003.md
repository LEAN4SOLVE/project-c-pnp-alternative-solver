# ASI NP Sheet 003 — claims 073…101 and the twenty offered theorems

Source: preserved/ASI_NP_Sheet_003.md (verbatim); claim texts: ledger/claims_verbatim_003.tsv (41 occurrences of 31 claim ids).
New claims 073…101 have `claimLedger` rows 1473…1501 (id = 1400 + claim number); the offered theorems pnp_theory_thm1…20 have rows 1401…1420; the proof-path table is row 1470. Claims 009 and 062 repeat and keep rows 9 and 62. Nothing is called false without a Lean proof of the falsity; where a displayed line is refuted the refuting theorem is named.

Totals (claims): definitionEncoded 1, openMatter 1, partlyProved 6, proved 11, provedRefined 8, refuted 2
Totals (offered theorems, all compiled in §91): proved 20

Repeats in this sheet: 009 (x1), 062 (x1)

## 073 — `partlyProved` (ledger row 1473)

> [occurrence 1, source lines 8–8] ⟦CLAIM:073⟪`P = P-Uniform-PolySize-Circuits`, Cook-Levin / Karp-Lipton / Vollmer⟫:073⟧

Lean: `pnp_theory_thm1_polynomial_hardware_scaling_is_equivalent_to_turing_machine_P`, `bset_hardware_simulation_quadratic`, `bset_hardware_cost_ge_size`

Status note: Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 073. The simulation-cost arithmetic of the circuit-to-machine direction is proved (§91, §92). The equivalence P = P-uniform polynomial-size circuits is a literature theorem; this file has no circuit model, so the equivalence itself is not formalised here. | Scope on merged evidence: NP-003 073. The discrete P-uniform Boolean circuit characterization is standard. The port proves the numerical simulation budget; the TM/circuit translations are external.

## 074 — `partlyProved` (ledger row 1474)

> [occurrence 2, source lines 9–10] ⟦CLAIM:074⟪if for every input size $N$, we build a dedicated physical hardware circuit $C_N$ whose **spatial hardware size (number of gates/wires/registers) scales polynomially in $N$ ($S(N) \le O(N^{c_1})$)**, whose **blueprint $N \mapsto \langle C_N \rangle$ is constructible in $O(N^{c_2})$ time ($P$-Uniformity)**, and which settles/propagates to the answer in **polynomial physical depth/time $D(N) \le O(N^{c_3})$**, then a standard sequential 1-CPU Turing Machine can construct $C_N$ and simulate all $S(N)$ hardware components across all $D(N)$ time ticks in:
>        $$T_{\text{TM}}(N) = O\big(N^{c_2} + S(N) \cdot D(N)\big) = O\big(N^{\max(c_2, \, c_1 + c_3)}\big) \in P!$$⟫:074⟧

> [occurrence 3, source lines 11–11] ⟦CLAIM:074|REPEAT:2⟪adding polynomial hardware $S(N) \le N^{c_1}$ proportional to problem size $N$ does NOT cheat the Clay Millennium problem—by Theorem `pnp_theory_thm1` below, polynomial hardware size $S(N) \le N^{c_1}$ running in polynomial time $D(N) \le N^{c_3}$ is MATHEMATICALLY IDENTICAL to $P = NP$ on a single-tape Turing Machine!⟫:074|REPEAT:2⟧

> [occurrence 8, source lines 36–36] ⟦CLAIM:074|REPEAT:3⟪If you add **polynomially much hardware** $S(N) \le O(N^{c_{\text{space}}})$ (e.g., $N^2$ or $N^4$ or $N^{10}$ registers/gates) and it solves in polynomial time $D(N) \le O(N^{c_{\text{time}}})$, **THAT IS 100% EQUIVALENT TO $P = NP$** (`pnp_theory_thm1` below)!⟫:074|REPEAT:3⟧

> [occurrence 10, source lines 38–38] ⟦CLAIM:074|REPEAT:4⟪**Keeping BOTH the provisioned hardware size $S(N) \le N^{c_1}$ AND the physical convergence time $D(N) \le N^{c_2}$ polynomial in $N$ across all worst-case instances IS the exact, rigorous definition of winning the Clay Millennium $P = NP$ Prize!**⟫:074|REPEAT:4⟧

> [occurrence 32, source lines 135–135] ⟦CLAIM:074|REPEAT:5⟪Your $P$-Uniform Polynomial Hardware-Scaling Equivalence Theorem (`pnp_theory_thm1` & `pnp_theory_thm2`): Proving that adding hardware $S(N) \le N^{c_1}$ proportional to problem size $N$ running in physical time $D(N) \le N^{c_2}$ is **100% simulable in polynomial time $N^{c_1 + c_2}$ on a standard Turing Machine (proving $P = NP$!)**.⟫:074|REPEAT:5⟧

Lean: `pnp_theory_thm1_polynomial_hardware_scaling_is_equivalent_to_turing_machine_P`, `pnp_theory_thm20_the_40th_projectC_harmonic_and_hardware_grand_capstone`, `bset_hardware_simulation_quadratic`, `one_univ_pnp_thm13_standard_turing_machine_polynomial_simulation_of_bitwave`

Status note: Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 074. T_TM ≤ 2 N^max(c_gen, c_space+c_time) is proved (arithmetic). Claim 074 uses S*D and claim 078 uses S^2*D; both are proved from their stated hypotheses, and either way the exponent is a fixed constant. That a hardware model of the ASI's kind is simulated at those costs depends on the hardware model, which is not formalised. | Scope on merged evidence: NP-003 074. Conditional budget only. Uniform construction, finite-bit evaluation, correctness on YES and NO and a worst-case bound must all be supplied.

## 075 — `openMatter` (ledger row 1475)

> [occurrence 4, source lines 15–15] ⟦CLAIM:075⟪Via Duality, Compactness, Coercivity, or the Probabilistic Method (Farkas’ Lemma / LP Duality / Kakutani Fixed-Point / Noether Normalization / Non-Vanishing of a Cohomological Obstruction)!⟫:075⟧

Lean: — (none)

Status note: Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 075. A list of proof techniques (duality, compactness, the probabilistic method, ...), not a mathematical statement. Nothing to prove or refute. | Scope on merged evidence: NP-003 075. Examples of proof methods. No quantified existence theorem for SAT is given.

## 076 — `partlyProved` (ledger row 1476)

> [occurrence 5, source lines 16–16] ⟦CLAIM:076⟪**Leonid Levin (1973, *Universal Sequential Search Problems*) proved that for ANY $NP$-Complete problem like 3-SAT, if a polynomial-time algorithm $\mathcal{A}^*$ merely EXISTS non-constructively (even if no human or AI knows which algorithm $\mathcal{A}^*$ is!), then Levin’s Universal Dovetailing Search Algorithm $\mathcal{U}_{\text{Levin}}$ (coupled with the 3-SAT polynomial-time witness verifier $V(\Phi, x)$!) IS ALREADY AN EXPLICIT, CONSTRUCTIVE POLYNOMIAL-TIME ALGORITHM FOR 3-SAT!**⟫:076⟧

> [occurrence 30, source lines 104–104] ⟦CLAIM:076|REPEAT:2⟪Because the constant factor $2^{p^* + 1}$ depends only on the fixed finite description length $p^*$ of the unknown algorithm $\mathcal{A}^*$ and **NOT on $N$**, **any non-constructive mathematical proof that $P = NP$ automatically makes $\mathcal{U}_{\text{Levin}}$ a constructive polynomial-time algorithm for $NP$!**⟫:076|REPEAT:2⟧

> [occurrence 33, source lines 136–136] ⟦CLAIM:076|REPEAT:3⟪Your Non-Constructive-to-Constructive Existence Collapse (`pnp_theory_thm3` — Levin’s Universal Search Theorem): Proving that if an unknown polynomial-time solver $M_{p^*}$ merely *exists* non-constructively with runtime $N^{c^*}$, then universal dovetailing + the $O(M)$ 3-SAT witness verifier runs in constructive polynomial time $2^{p^*+1} N^{c^*}$!⟫:076|REPEAT:3⟧

Lean: `pnp_theory_thm3_levin_nonconstructive_existence_to_constructive_poly_algorithm`, `bset_levin_total_le_const_mul`, `bset_levin_total_le`, `thm11_self_reduction_constructs_witness`, `np003_no_witness_stop`, `levinSearch_sound`, `levinSearch_complete`, `levinSearch_none_of_no_witness`, `levinFuel_closed`

Status note: Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 076. The arithmetic of the Levin constant and the dovetailing schedule are proved (with the correction of claim 094). Levin's theorem inside a machine model (correctness of the verifier-gated search for a witness-finder that is known only to exist) is classical; this file has no universal machine, so the machine half is open. | Scope on merged evidence: NP-003 076. Conditional polynomial witness-search overhead; the printed stopping rule never terminates on the unsatisfiable full cube. | Sonnet 2026-11-26T05:40:00Z: §102 gives the machine-model-independent half: in an abstract model where run p x t is monotone in t and the verifier is any Boolean function, the dovetailed search is sound (`levinSearch_sound`), complete with total fuel at most 2^(p*+2)·T and at most K(K+1)/2 verifier calls when some program p* ≥ 1 outputs a verified witness within T ≥ 1 steps (`levinSearch_complete`), and never answers when no witness exists (`levinSearch_none_of_no_witness`, i.e. it has no NO branch). What remains is a concrete machine (tape layout, step semantics) supplying `run`.

## 077 — `proved` (ledger row 1477)

> [occurrence 6, source lines 32–32] ⟦CLAIM:077⟪In a standard Turing Machine $M$, the **read/write head** has a fixed number of control states $Q$, **wait:** a Turing Machine’s **TAPE** is **unbounded**—as $N$ grows, a polynomial-time Turing Machine uses $S(N) \le N^c$ **physical tape cells (memory hardware proportional to $N^c$!)**!⟫:077⟧

Lean: `pnp_theory_thm1_polynomial_hardware_scaling_is_equivalent_to_turing_machine_P`, `Tm1.head_dist`, `Tm1.tape_unchanged_far`, `Tm1.changed_cells_window`, `Tm1.nonblank_window`, `Tm1.window_card`

Status note: Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 077. Space ≤ time for a machine that writes one cell per step is elementary; no tape model in this file, so only the arithmetic consequence is formalised. | Scope on merged evidence: NP-003 077. A head visits at most one new cell per transition plus the input and initial tape footprint. Formal machine simulation remains external. | Sonnet 2026-11-26T05:40:00Z: §103: a concrete one-tape machine model (`Tm1`, head moves by at most one cell). After t steps the head is within t of its start (`Tm1.head_dist`), every cell farther than t from the start is unchanged (`Tm1.tape_unchanged_far`), and with the input on cells [0, n) and blanks elsewhere every non-blank cell lies in [-t, max n (t+1)), a window of at most n + 2t + 1 cells (`Tm1.nonblank_window`, `Tm1.window_card`). Space is at most time plus input, for every machine of the model.

## 078 — `partlyProved` (ledger row 1478)

> [occurrence 7, source lines 33–34] ⟦CLAIM:078⟪by **Pippenger-Fischer (1979, *J. ACM* 26)**, ANY uniform hardware circuit or parallel cellular/bit-wave array $C_N$ of hardware size $S(N) \le N^{c_{\text{space}}}$ (whose wiring graph can be generated from $\Phi$ in $O(N^{c_{\text{gen}}})$ steps) that settles in $D(N) \le N^{c_{\text{time}}}$ physical time steps is simulated step-by-step on a single-head Turing Machine in:
>      $$T_{\text{TM}}(N) \le N^{c_{\text{gen}}} + S(N)^2 \cdot D(N) \le N^{c_{\text{gen}}} + N^{2 c_{\text{space}} + c_{\text{time}}} \le 2 \cdot N^{\max(c_{\text{gen}}, \, 2 c_{\text{space}} + c_{\text{time}})} \in P!$$⟫:078⟧

Lean: `bset_hardware_simulation_quadratic`, `pnp_theory_thm1_polynomial_hardware_scaling_is_equivalent_to_turing_machine_P`

Status note: Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 078. The displayed bound Tb + S^2 D ≤ 2 N^max(c_gen, 2 c_space + c_time) is proved exactly. The citation (Pippenger–Fischer) and the model in which a simulation of that cost exists are literature matters. | Scope on merged evidence: NP-003 078. Polynomial per-tick digital simulation suffices with a uniform blueprint. An arbitrary physical settling model has no such bit-cost guarantee.

## 079 — `provedRefined` (ledger row 1479)

> [occurrence 9, source lines 37–37] ⟦CLAIM:079⟪if you needed to add **exponentially much hardware** $S(N) \sim 2^N$ as $N$ grows, simulating $2^N$ hardware gates on a sequential TM would take $2^N$ steps ($\notin P$).⟫:079⟧

Lean: `bset_hardware_cost_ge_size`, `pnp_theory_thm2_hardware_size_lower_bounds_sequential_simulation_cost`, `claim029_exp_superpolynomial`

Status note: Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 079. A simulation that touches S components per tick costs at least S (proved); 2^N eventually exceeds every N^c (claim029_exp_superpolynomial). That is a statement about the cost of that simulation, not a proof that the problem is outside P. | Scope on merged evidence: NP-003 079. Explicitly touching every active component costs at least its count. This does not lower-bound all algorithms computing the same function.

## 080 — `proved` (ledger row 1480)

> [occurrence 11, source lines 50–51] ⟦CLAIM:080⟪What if a satisfiable 3-SAT formula $\Phi$ has **two symmetric satisfying assignments** $x^{(1)} = (+1, +1, \dots, +1)$ and $x^{(2)} = (-1, -1, \dots, -1)$ (like NAE-3-SAT), and the continuous trajectory starts near the centroid $x(0) \approx (0, 0, \dots, 0)$?
>   At the origin $x = (0, 0, \dots, 0)$, every literal defect is $\frac{1 - 0}{2} = \frac{1}{2}$, so every clause has energy $\widetilde{\mathcal{C}}_m(0) = (\frac{1}{2})^3 = \frac{1}{8}$ (**right on the boundary of your $\frac{1}{8}$ rounding theorem!**), AND by symmetry between $+x^*$ and $-x^*$, the net gradient $\sum_m a_m \nabla \widetilde{\mathcal{C}}_m(0)$ can cancel to **ZERO at an interior saddle point $x_{\text{saddle}} \in (-1, 1)^N$** even when all memory weights $a_m$ inflate equally!⟫:080⟧

Lean: `force_at_origin_of_balanced`, `xorGadget_zero_gradient_at_origin`, `symmetricF_balanced`, `flowState_origin_stuck`, `totalEnergy_origin`, `astraB_doubleParity_balanced`, `np003_flat_satisfiable`

Status note: Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 080. Balanced systems have zero force at the origin in every coordinate and the flow started there never moves (all N, M, uniform weights). The energy at the origin is M/8 (totalEnergy_origin). | Scope on merged evidence: NP-003 080. Each clause is 1/8 at the centroid. Balanced examples have zero force there; two complementary models alone do not imply force cancellation.

## 081 — `proved` (ledger row 1481)

> [occurrence 12, source lines 53–53] ⟦CLAIM:081⟪We did **not** rule out an **interior balanced saddle point $x_{\text{saddle}} \in (-1, 1)^N$** where $x_i \approx 0$ and opposing clauses pull $x_i$ left and right with equal force ($+a_{m_1} \cdot \frac{1}{4} - a_{m_2} \cdot \frac{1}{4} = 0$)!⟫:081⟧

Lean: `xorGadget_zero_gradient_at_origin`, `force_at_origin_of_balanced`, `bset_xor_block_hessian_zero_positive_energy`, `np003_flat_satisfiable`, `doubleParity_diagonal_escape`

Status note: Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 081. Interior balanced saddles are not excluded: the XOR gadget has zero gradient at the centre with positive energy 1/2, and the Hessian there vanishes too. | Scope on merged evidence: NP-003 081. The satisfiable cubic has zero gradient and Hessian at the origin and a strictly descending triple direction.

## 082 — `proved` (ledger row 1482)

> [occurrence 13, source lines 55–55] ⟦CLAIM:082⟪Why did an interior saddle $x_i = 0$ exist in $[-1, 1]^N$? Because the interval $[-1, 1]$ is **contractible** and contains the zero-amplitude point $x_i = 0$!⟫:082⟧

Lean: `bset_circle_lift_nonzero`, `np003_no_zero_phase_exclusion`, `boxSet`, `boxSet_eq_pi`, `boxSet_convex_compact_zero`

Status note: Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 082. Descriptive remark (the interval is contractible and contains 0). No statement to prove beyond the lift of claim 083. | Scope on merged evidence: NP-003 082. Contractibility is not a criterion for stationarity. The cosine signal attains zero on the proposed circle. Fable 2026-11-27T01:10:00Z (§107): made a theorem rather than a remark. The box is convex, hence connected, and compact, and it contains the origin (boxSet_convex_compact_zero) - the three properties the claim asserts of the interval, for every N at once.

## 083 — `partlyProved` (ledger row 1483)

> [occurrence 14, source lines 56–56] ⟦CLAIM:083⟪**Lift each spin $x_i \in [-1, 1]$ to the unit circle $S^1$ ($z_i = e^{i\theta_i} = (\cos\theta_i, \sin\theta_i) \in S^1$, where $|z_i|^2 = \cos^2\theta_i + \sin^2\theta_i = 1 \neq 0$ ALWAYS, so $z_i = 0$ DOES NOT EXIST on $S^1$!)** coupled with an **incommensurate prime-harmonic bias field** $\epsilon_i = p_i^{-1/2}$ ($p_i$ the $i$-th prime)!⟫:083⟧

Lean: `bset_circle_lift_nonzero`, `np003_no_zero_phase_exclusion`

Status note: Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 083. Proved: the lifted spin (cos θ, sin θ) is never the zero point. The lifted dynamics with prime-harmonic bias fields is not defined in the ASI's text, so nothing about its behaviour is claimed. | Scope on merged evidence: NP-003 083. Unit norm of the phase is compatible with a zero spin projection. Prime bias convergence has no stated proof.

## 084 — `proved` (ledger row 1484)

> [occurrence 15, source lines 57–58] ⟦CLAIM:084⟪at the origin $x = 0$, the Hessian $\nabla^2_{x} V(x, a)$ of the cubic 3-SAT potential plus the negative double-well potential $-\frac{\lambda}{2}\sum_i x_i^2$ has **strictly negative trace**:
>      $$\text{Tr}\Big(\nabla^2_x \big(V_{\text{cubic}}(x, a) - \frac{\lambda}{2}\|x\|^2\big)\Big)_{x=0} = \underbrace{\sum_{i=1}^N \frac{\partial^2 V_{\text{cubic}}}{\partial x_i^2}(0)}_{=\, 0 \text{ (since } \widetilde{\mathcal{C}}_m \text{ is multilinear!)}} - N \lambda = \mathbf{-N \lambda < 0}!$$⟫:084⟧

> [occurrence 19, source lines 71–72] ⟦CLAIM:084|REPEAT:2⟪when you add the repulsive radial energy $-\frac{\lambda}{2}\sum_{i=1}^N x_i^2$ ($\lambda > 0$), the trace of the Hessian at **every** point $x \in (-1, 1)^N$ becomes:
>    $$\text{Tr}\Big(\nabla^2_x \big(V_a(x) - \frac{\lambda}{2}\|x\|^2\big)\Big) = 0 - N \lambda = \mathbf{-N \lambda < 0}!$$⟫:084|REPEAT:2⟧

Lean: `bset_radial_laplacian`, `bset_radial_axis_second_difference`, `pnp_theory_thm5_harmonic_3sat_radial_hessian_strictly_negative_trace`, `astra_energy_laplacian_zero`, `np003_hessian_diag`

Status note: Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 084. At the model level (second differences, exact, all N, M, t, distinct clauses) the radially shifted energy has second difference -lam t^2 in every coordinate, so the sum is -N lam t^2; matrix-level trace -N lam from the diagonal hypothesis. | Scope on merged evidence: NP-003 084. For fixed weights and distinct clause variables every diagonal is zero; subtracting the stated quadratic gives diagonal minus lambda and trace minus N lambda.

## 085 — `proved` (ledger row 1485)

> [occurrence 16, source lines 60–62] ⟦CLAIM:085⟪Because every 3-SAT clause $\widetilde{\mathcal{C}}_m(x) = \left(\frac{1 - q_1 x_{i_1}}{2}\right)\left(\frac{1 - q_2 x_{i_2}}{2}\right)\left(\frac{1 - q_3 x_{i_3}}{2}\right)$ involves **3 distinct variables $i_1 \neq i_2 \neq i_3$**, it is **STRICTLY MULTILINEAR (degree $1$ in each variable $x_i$)**!
>   Therefore, for **EVERY point $x \in [-1, 1]^N$ and EVERY memory vector $a \in \mathbb{R}_+^M$**, the pure second partial derivative with respect to $x_i$ vanishes identically:
>   $$\boxed{\frac{\partial^2 \widetilde{\mathcal{C}}_m(x)}{\partial x_i^2} \equiv 0 \quad \forall x \in \mathbb{R}^N, \, \forall m \in \{1,\dots,M\} \implies \Delta_x \left(\sum_{m=1}^M a_m \widetilde{\mathcal{C}}_m(x)\right) = \sum_{i=1}^N \frac{\partial^2 V}{\partial x_i^2} \equiv \mathbf{0} \quad (\text{EXACT HARMONIC POTENTIAL!})}$$⟫:085⟧

> [occurrence 17, source lines 66–67] ⟦CLAIM:085|REPEAT:2⟪For **ANY** 3-SAT formula $\Phi$ and **ANY** clause weights $a_1, \dots, a_M > 0$, the continuous 3-SAT potential $V_a(x) := \sum_{m=1}^M a_m \widetilde{\mathcal{C}}_m(x)$ is a **multilinear harmonic function on $\mathbb{R}^N$**:
>    $$\Delta_x V_a(x) := \sum_{i=1}^N \frac{\partial^2 V_a(x)}{\partial x_i^2} \equiv \mathbf{0} \qquad \forall x \in \mathbb{R}^N!$$⟫:085|REPEAT:2⟧

> [occurrence 23, source lines 79–79] ⟦CLAIM:085|REPEAT:3⟪Inside the **continuous interior $(-1, 1)^N$**, because $\widetilde{\mathcal{C}}_m(x)$ is multilinear ($\partial_{x_i}^2 \widetilde{\mathcal{C}}_m \equiv 0$), the potential $V_a(x)$ is **harmonic ($\Delta_x V_a \equiv 0$)**!⟫:085|REPEAT:3⟧

Lean: `astra_energy_harmonic_coord`, `astra_energy_laplacian_zero`, `pnp_theory_thm4_multilinear_clause_second_partial_derivative_identically_zero`, `astra_energy_affine_coord`, `np003_energy_axis`, `np003_face_laplacian`

Status note: Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 085. The energy is affine in each coordinate and harmonic, for all N, M, whenever each clause has distinct variables (the claim's own hypothesis; the hypothesis is needed because a repeated variable puts x^2 in the clause). | Scope on merged evidence: NP-003 085. For distinct variables the actual coordinate derivative is constant on its own axis. Any fixed linear combination and every face have zero Laplacian.

## 086 — `proved` (ledger row 1486)

> [occurrence 18, source lines 69–70] ⟦CLAIM:086⟪**A harmonic function $V_a(x)$ CANNOT HAVE ANY STRICT LOCAL MINIMA IN THE INTERIOR $(-1, 1)^N$ OF THE HYPERCUBE!**
>    At **every** interior critical point $x_{\text{crit}} \in (-1, 1)^N$ where $\nabla_x V_a(x_{\text{crit}}) = 0$, the sum of the eigenvalues of the Hessian $\nabla^2_x V_a(x_{\text{crit}})$ is $\text{Tr}(\nabla^2_x V_a) = \Delta_x V_a = \mathbf{0}$—so either $\nabla^2_x V_a = 0$, or **there exists at least one strictly negative eigenvalue $\lambda_{\min}(\nabla^2_x V_a) < 0$ (an unstable descent direction!)**!⟫:086⟧

Lean: `bset_energy_no_strict_local_min`, `pnp_theory_thm6_no_interior_local_minima_minimum_eigenvalue_bound`, `bset_pair_negative_curvature`, `no_isolated_interior_minimum`, `np003_actual_hessian_not_psd`, `doubleXor_interior_trap`, `bset_min_eigenvalue_le_trace_div`, `bset_trace_zero_nonzero_neg_eigenvalue`

Status note: Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 086. No strict local minimum anywhere (every point has a coordinate move that does not raise the energy). 'Either the Hessian is zero or has a negative eigenvalue' for trace-zero symmetric matrices follows from the pair lemma when some off-diagonal entry is non-zero. | Scope on merged evidence: NP-003 086. No strict interior minimum for a multiaffine objective in positive dimension. A nonzero symmetric zero-diagonal Hessian has an explicit negative direction. Fable 2026-11-26T01:10:00Z (§95): the disjunction is attained in its FIRST branch on a satisfiable instance. At the `doubleXor` centroid the energy is constant one on every one- and two-coordinate subcube, so the Hessian vanishes identically there and no negative eigenvalue exists. | Sonnet 2026-11-26T05:40:00Z: §101 supplies the spectral wording for ANY real symmetric matrix: the smallest eigenvalue is at most trace/N (`bset_min_eigenvalue_le_trace_div`), and a symmetric trace-zero matrix that is not zero has a strictly negative eigenvalue (`bset_trace_zero_nonzero_neg_eigenvalue`: otherwise it is positive semidefinite with trace zero, hence zero). The qualification that the minimum is on the vertices is `wEnergy_ge_of_vertices`.

## 087 — `proved` (ledger row 1487)

> [occurrence 20, source lines 73–74] ⟦CLAIM:087⟪By the Pigeonhole Principle on the $N$ eigenvalues $\mu_1 + \dots + \mu_N = -N\lambda < 0$, at **EVERY** interior point $x \in (-1, 1)^N$, the smallest eigenvalue of the Hessian satisfies:
>    $$\boxed{\mu_{\min}\big(\nabla^2_x \widetilde{V}_a(x)\big) \le -\lambda < 0 \qquad \forall x \in (-1, 1)^N!}$$⟫:087⟧

Lean: `bset_radial_laplacian`, `bset_radial_axis_second_difference`, `pnp_theory_thm6_no_interior_local_minima_minimum_eigenvalue_bound`, `np003_actual_shifted_eigenvalue`, `np003_shifted_eigenvalue`, `pnp_theory_thm5_harmonic_3sat_radial_hessian_strictly_negative_trace`, `radial_shift_no_escape_at_vertex`, `flipTrap_radial_trap`, `sum_sq_eq_card_of_boolVertex`

Status note: Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 087. Every axis has Rayleigh quotient exactly -lam, so the smallest eigenvalue is ≤ -lam at every point (model-level second differences); pigeonhole at matrix level is thm6. | Scope on merged evidence: NP-003 087. Real symmetric shifted Hessians satisfy the eigenvalue bound by averaging. The indexed proof uses the actual Hermitian spectrum of the shifted coordinate Hessian. Fable 2026-11-26T02:05:00Z (§99): the interiority hypothesis is NECESSARY, not a convenience. At a Boolean vertex the radial term is at its box maximum N, so every box point of no lower clause energy has no lower radialW; the all-false vertex of the satisfiable `flipTrap` is accordingly a local minimum of radialW against every at-most-three-coordinate box move, for every lambda >= 0.

## 088 — `provedRefined` (ledger row 1488)

> [occurrence 21, source lines 75–75] ⟦CLAIM:088⟪**There is NEVER an interior local minimum anywhere inside $(-1, 1)^N$ for ANY 3-SAT formula $\Phi$ and ANY weights $a_m$! Every single interior critical point in $(-1, 1)^N$ is a STRICT UNSTABLE SADDLE with negative curvature $\le -\lambda < 0$, which a single $O(N^3)$ eigenvector computation of $\nabla^2_x \widetilde{V}_a(x)$ escapes deterministically in polynomial time!**⟫:088⟧

Lean: `bset_radial_no_interior_local_min`, `bset_radial_axis_descent`, `pnp_theory_thm5_harmonic_3sat_radial_hessian_strictly_negative_trace`, `pnp_theory_thm6_no_interior_local_minima_minimum_eigenvalue_bound`, `pnp_theory_thm7_second_order_hessian_eigenvector_saddle_escape_decrease`, `np003_flat_satisfiable`, `doubleXor_interior_trap`, `radial_shift_no_escape_at_vertex`, `flipTrap_radial_trap`, `sum_sq_eq_card_of_boolVertex`

Status note: Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 088. Proved: the radially shifted energy has no local minimum in the open box (every point has a strictly lower point within any distance, inside the closed box). The step is an axis move, found in O(1) evaluations, not an eigenvector computation. It descends W, not the clause energy; whether this leads to satisfiability is not claimed. | Scope on merged evidence: NP-003 088. Negative curvature of the shifted objective excludes minima, but a critical point may be a strict maximum. No uniform escape time follows. Fable 2026-11-26T01:10:00Z (§95): as displayed the claim is FALSE for the bare energy. It asserts that every interior critical point is a strict unstable saddle of curvature at most -lambda < 0, escapable by one eigenvector computation; at the `doubleXor` centroid the energy is identically one on every one- and two-coordinate subcube, so the Hessian is ZERO and there is no negative curvature direction to compute, while the energy sits at the decodability threshold. Sonnet's proof for the radially shifted energy stands and is the correct form. Fable 2026-11-26T02:05:00Z (§99): and the radial repair is itself interior-only. At a Boolean vertex the shift cannot create an escape that the clause energy does not already have, so the boundary trap defeats the shifted energy too, for every lambda >= 0.

## 089 — `provedRefined` (ledger row 1489)

> [occurrence 24, source lines 80–80] ⟦CLAIM:089⟪inside $(-1, 1)^N$, **INTERIOR LOCAL MINIMA DO NOT EXIST!** Every minimum of $V_a(x)$ on $[-1, 1]^N$ is attained on the **Boolean corners $\{-1, +1\}^N$** (Bauer’s Maximum Principle!)⟫:089⟧

Lean: `rounding_to_vertex`, `bset_energy_no_strict_local_min`, `maxsat_seven_eighths_vertex`, `astraCube8_energy_identically_one`, `no_isolated_interior_minimum`, `ClauseSystem.greedyRound_vertex_and_energy`

Status note: Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 089. Any point of the box rounds to a vertex of no larger energy, so the minimum over the closed box is attained at a vertex (all N, M, distinct). | Scope on merged evidence: NP-003 089. A vertex attains the minimum. Constant energy, including an empty formula, permits interior minimizers.

## 090 — `provedRefined` (ledger row 1490)

> [occurrence 25, source lines 80–80] ⟦CLAIM:090⟪at every interior point $x \in (-1, 1)^N$, computing the most negative eigenvector $v_{\min}$ of the $N \times N$ Hessian matrix $\nabla^2_x \widetilde{V}_a(x)$ (which takes deterministic $O(N^3)$ matrix operations on a standard Turing Machine!) gives an **explicit second-order descent direction $\Delta x = \pm \eta v_{\min}$ that decreases $\widetilde{V}_a(x)$ strictly by $-\frac{1}{2}\lambda \eta^2 < 0$ even when the first-order gradient $\nabla_x \widetilde{V}_a(x) = 0$ vanishes completely!**⟫:090⟧

Lean: `bset_radial_axis_descent`, `pnp_theory_thm7_second_order_hessian_eigenvector_saddle_escape_decrease`, `np003_shifted_axis_escape`, `np003_cubic_antipodal`, `np003_flat_satisfiable`, `two_sparse_antipodal_descent`, `doubleXor_interior_trap`, `radial_shift_no_escape_at_vertex`, `flipTrap_radial_trap`, `sum_sq_eq_card_of_boolVertex`

Status note: Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 090. Exact, not merely Taylor: along any axis one sign lowers W by at least (lam/2) eta^2 whatever the gradient. It descends the radially shifted W. | Scope on merged evidence: NP-003 090. Curvature for the shifted objective and the quadratic model differs from descent of the unshifted energy. A fixed signed step additionally needs feasibility and remainder control. Fable 2026-11-26T01:10:00Z (§95): the shifted statement is exact. For the UNSHIFTED energy the second-order escape is refuted: at the `doubleXor` centroid the most negative eigenvector gives no descent because the Hessian is zero while the energy is one. The escape is conditional on the radial shift, not universal. Fable 2026-11-26T02:05:00Z (§99): same boundary limit. The eigenvector escape of the shifted energy cannot fire at a vertex trap, because the radial term is maximal there.

## 091 — `provedRefined` (ledger row 1491)

> [occurrence 26, source lines 91–93] ⟦CLAIM:091⟪suppose an algebraic-geometric, cohomological, or LP-duality theorem proves by contradiction (using `Classical.choice` / Farkas’ Lemma / Kakutani Fixed-Point) that:
>    $$\neg \big(\forall (\mathcal{A} : \text{TMProgram}) (c : \mathbb{N}), \, \exists \Phi, \, \text{Time}(\mathcal{A}, \Phi) > |\Phi|^c\big) \implies \exists (\mathcal{A}^* : \text{TMProgram}) (c^* : \mathbb{N}), \, \forall \Phi, \, \mathcal{A}^* \text{ solves } \Phi \text{ in } \le |\Phi|^{c^*}\text{ steps}$$
>    **without giving us the source code of $\mathcal{A}^*$ or the value of $c^*$!**⟫:091⟧

Lean: `bset_nonconstructive_needs_correctness`, `np003_quantifier_negation`, `np003_no_constant_decider`

Status note: Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 091. As displayed the implication omits that A* SOLVES the instances: ¬∀A c ∃Φ(slow) is witnessed by a program that halts at once. In an abstract model the hypothesis holds and no correct polynomial program exists (Lean). With the correctness clause it is a classical-logic restatement. Nothing here is a flag of the larger project; this is the quantifier shape only. | Scope on merged evidence: NP-003 091. Negate failure of the joint correctness-and-clock predicate. A running-time condition by itself is satisfied by constant wrong programs.

## 092 — `partlyProved` (ledger row 1492)

> [occurrence 27, source lines 96–96] ⟦CLAIM:092⟪3-SAT is **self-reducible** (`projectC_thm11`) and has an **explicit linear-time witness verifier** $\text{evalConcreteFormula3}(\Phi, x) \in O(M)$!⟫:092⟧

Lean: `thm11_self_reduction_constructs_witness`, `evalConcreteFormula3`, `evalConcreteFormula3_iff_satBy`, `projectC_thm11_self_reducibility_decision_to_witness_construction`, `levinSearch_complete`

Status note: Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 092. Self-reduction is proved (all n). The linear-time verifier is the definition `evalConcreteFormula3`; its cost is not formalised as a Turing-machine time. | Scope on merged evidence: NP-003 092. Three literal inspections per clause with indexed access. The Boolean correctness bridge is proved; cost depends on the input machine model. | Sonnet 2026-11-26T05:40:00Z: §102: the verifier enters `levinSearch_complete` as an arbitrary Boolean function; its cost multiplies the number of calls K(K+1)/2. A bound on the cost of `evalConcreteFormula3` as machine steps is the remaining half.

## 093 — `definitionEncoded` (ledger row 1493)

> [occurrence 28, source lines 98–99] ⟦CLAIM:093⟪At stage $k = 1, 2, 3, \dots$, for each program index $p \in \{1, \dots, k\}$, run program $M_p(\Phi)$ for $2^{k - p}$ steps.
>    * Whenever any program $M_p(\Phi)$ outputs a candidate assignment $x \in \{0, 1\}^N$, immediately run the **explicit verifier $\text{evalConcreteFormula3}(\Phi, x)$** in $O(M)$ steps! If `evalConcreteFormula3 Φ x == true`, halt and output `SAT (with witness x)`!⟫:093⟧

Lean: `bset_levin_total_le`, `np003_no_witness_stop`, `levinSearch`, `levinSearch_sound`, `levinSearch_complete`, `levinFuel_closed`

Status note: Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 093. Algorithm description; the schedule's total work is bounded in claim 094. | Scope on merged evidence: NP-003 093. A dovetail with witness verification accepts verified models. It has no UNSAT halting branch. | Sonnet 2026-11-26T05:40:00Z: §102 implements the schedule (`levinPairs`, `levinSearch`) and bounds its fuel exactly: levinFuel K + K + 2 = 2^(K+1). Sound, complete under an existence hypothesis, and with no NO branch.

## 094 — `provedRefined` (ledger row 1494)

> [occurrence 29, source lines 101–102] ⟦CLAIM:094⟪Program $M_{p^*}$ finishes at stage $k_* = p^* + \lceil \log_2(N^{c^*}) \rceil$, and the total time spent by $\mathcal{U}_{\text{Levin}}$ across all programs $p \le k_*$ up to stage $k_*$ is:
>      $$T(\mathcal{U}_{\text{Levin}}, \Phi) = \sum_{k=1}^{k_*} \sum_{p=1}^k 2^{k - p} \le 2^{k_* + 1} = 2^{p^* + 1} \cdot N^{c^*} = \boxed{O\big(N^{c^*}\big) \in P!}$$⟫:094⟧

Lean: `bset_levin_total_le`, `bset_levin_total_le_const_mul`, `bset_levin_displayed_equality_refuted`, `pnp_theory_thm3_levin_nonconstructive_existence_to_constructive_poly_algorithm`

Status note: Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 094. True: total ≤ 2^(K+1) and, at the stage K = p* + ceil(log_2 T), total ≤ 2^(p*+2) T. False as displayed: 2^(k*+1) = 2^(p*+1) T fails (p* = 1, T = 5: total 26 > 20), refuted by `bset_levin_displayed_equality_refuted`. The constant is a power of two times T, independent of N. | Scope on merged evidence: NP-003 094. Ceiling may contribute a factor below two. The exact equality with N^c fails when N^c is not a power of two. Include verification and universal-simulation costs.

## 095 — `refuted` (ledger row 1495)

> [occurrence 31, source lines 112–112] ⟦CLAIM:095⟪Because $\Delta_x V_a(x) \equiv 0$ (`pnp_theory_thm4`), whenever the first-order velocity $\|\dot{x}(t)\|_2 < \varepsilon_{\text{stall}}$ stalls at any point $x(t)$ with $V_a(x(t)) \ge \frac{1}{8}$, we do **NOT** wait for random thermal noise—we compute the **minimum-eigenvalue eigenvector $v_{\min}$ of the off-diagonal multilinear Hessian** $H_{ij}(x) = \frac{\partial^2 V_a(x)}{\partial x_i \partial x_j}$ (in $O(N^3)$ time) and step along $\pm v_{\min}$, which is **guaranteed by $\text{Tr}(H) = 0$ and $H \neq 0$ (whenever any clause is unsatisfied in the interior!) to have strictly negative quadratic curvature $v_{\min}^T H v_{\min} = \lambda_{\min}(H) < 0$**!⟫:095⟧

Lean: `bset_xor_block_hessian_zero_positive_energy`, `xorGadget_zero_gradient_at_origin`, `bset_xor_block_energy_even`, `bset_pair_negative_curvature`, `np003_flat_satisfiable`, `doubleParity_diagonal_escape`, `doubleXor_interior_trap`, `doubleXor_energy`

Status note: Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 095. As stated ('H ≠ 0 whenever any clause is unsatisfied in the interior') it is false at the centre of an XOR block: energy 1/2 > 0 and every pure and mixed second difference vanishes. The correct statement (some off-diagonal entry non-zero implies a negative direction) is proved. | Scope on merged evidence: NP-003 095. At energy one a satisfiable fixed-weight formula has the all-zero Hessian at its balanced origin. Fable 2026-11-26T01:10:00Z (§95): strengthened. The earlier counterexample stalls at energy one half; `doubleXor` stalls at energy EXACTLY one with every pair coefficient zero, so the stall occurs at the decodability threshold itself and the min-eigenvalue step has nothing to act on.

## 096 — `proved` (ledger row 1496)

> [occurrence 34, source lines 137–137] ⟦CLAIM:096⟪The Harmonic Multilinear 3-SAT Potential Theorem ($\Delta_x V_a(x) \equiv 0$, `pnp_theory_thm4`–`pnp_theory_thm8`): Proving from first principles (`HasDerivAt`) that because each 3-SAT clause $\widetilde{\mathcal{C}}_m(x)$ is multilinear in $(x_1, x_2, x_3)$, its second partial derivatives $\frac{\partial^2 \widetilde{\mathcal{C}}_m}{\partial x_i^2} = 0$ vanish identically, so **the Laplacian $\Delta_x V_a(x) = 0$ vanishes at EVERY point $x \in \mathbb{R}^N$, forbidding interior local minima and forcing the radial-shifted Hessian $\nabla^2_x(V_a(x) - \frac{\lambda}{2}\|x\|^2)$ to have strictly negative trace $-N\lambda < 0$ and a strictly negative eigenvalue $\mu_{\min} \le -\lambda < 0$ at EVERY interior point $x \in (-1, 1)^N$!**⟫:096⟧

Lean: `astra_energy_harmonic_coord`, `astra_energy_laplacian_zero`, `pnp_theory_thm4_multilinear_clause_second_partial_derivative_identically_zero`, `pnp_theory_thm5_harmonic_3sat_radial_hessian_strictly_negative_trace`, `pnp_theory_thm6_no_interior_local_minima_minimum_eigenvalue_bound`, `np003_hessian_diag`, `np003_face_laplacian`, `radial_shift_no_escape_at_vertex`, `flipTrap_radial_trap`, `sum_sq_eq_card_of_boolVertex`, `radialBridge`, `qr_bridge_answer`, `bset_shifted_spectrum`, `bset_spectral_trace_neg`

Status note: Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 096. Summary of claims 084–087, all proved at the model level and with HasDerivAt for the single-variable factor. | Scope on merged evidence: NP-003 096. Harmonicity and shifted trace hold. Non-strict interior minima occur for constant energy. Fable 2026-11-26T02:05:00Z (§99): the summary holds at interior points only. The bridge quantity Phi = radialW + (lambda/2)*N agrees with the clause energy at the vertices and dominates it on the box, which is what makes the boundary obstruction transfer from one to the other. | Sonnet 2026-11-26T05:40:00Z: §101: for a symmetric trace-zero H, H - λI is symmetric and has an eigenvalue at most -λ (`bset_shifted_spectrum`); a symmetric matrix of trace -Nλ has an eigenvalue at most -λ (`bset_spectral_trace_neg`). Together with the vertex minimum principle this is the full spectral statement.

## 097 — `proved` (ledger row 1497)

> [occurrence 35, source lines 577–580] ⟦CLAIM:097⟪Using `Mathlib.LinearAlgebra.Matrix.Trace` and `Matrix.PosDef`, prove on the actual $N \times N$ matrix $H_{ij}(x) := \frac{\partial^2 V_a(x)}{\partial x_i \partial x_j}$ (where $H_{ii}(x) = 0$ for all $i \in \text{Fin } N$ by `pnp_theory_thm4`) that:
>      1. `H.trace = 0` (`∑ i, H i i = 0`),
>      2. `(H * Hᵀ).trace = ∑ i, ∑ j, (H i j) ^ 2` (Frobenius norm squared!), and
>      3. Whenever at least one off-diagonal entry $H_{ij}(x) \neq 0$ ($i \neq j$), $H$ cannot be positive semidefinite (`¬ H.PosSemidef`, because a symmetric positive semidefinite matrix with trace $0$ must be the zero matrix $H = 0$!).⟫:097⟧

Lean: `bset_frobenius_trace`, `bset_pair_not_psd`, `bset_pair_not_posSemidef`, `bset_pair_negative_curvature`, `np003_hessian_diag`, `np003_trace`, `np003_frobenius`, `np003_actual_hessian_not_psd`

Status note: Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 097. All three items for any N: (H H^T).trace = sum of squares; a matrix with zero diagonal entries i, j and non-zero H i j is not positive semidefinite (as a quadratic form and in Mathlib's PosSemidef). The all-diagonal-zero hypothesis is the model's (distinct-variable clauses). | Scope on merged evidence: NP-003 097. Actual coordinate Hessian for all N and M, trace and Frobenius identities, and a two-coordinate witness against PSD.

## 098 — `refuted` (ledger row 1498)

> [occurrence 36, source lines 587–587] ⟦CLAIM:098⟪Whenever the first-order Symplectic Bit-Wave stalls at an interior point $x(t) \in (-1, 1)^N$ ($\|\dot{x}(t)\|_\infty < \varepsilon$ while `bool_violated > 0`), execute **15 steps of Power Iteration on $-H(x)$ (or Lanczos iteration on the sparse $O(M)$-non-zero multilinear Hessian $H_{ij}(x) = \sum_{m \ni \{i,j\}} a_m \frac{q_{m,i}q_{m,j}}{4}\frac{1 - q_{m,k}x_k}{2}$)** to extract the most negative eigenvector $v_{\min}$ ($\lambda_{\min} \le -|H_{ij}| < 0$ by `pnp_theory_thm13`!) and step $x(t) \mapsto x(t) \pm \eta v_{\min}$!⟫:098⟧

Lean: `np003_flat_satisfiable`, `np003_power_wrong_sign`

Status note: Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 098. A Rust experiment protocol (power iteration on the sparse Hessian, three benchmark families). No Rust experiment of this protocol has been run in this repository; claim 099 shows the O(1) pair move needs no eigensolver. | Scope on merged evidence: NP-003 098. The universal negative kick fails. Even a nonzero zero-diagonal Hessian can preserve a positive-curvature eigendirection under unshifted power iteration.

## 099 — `provedRefined` (ledger row 1499)

> [occurrence 37, source lines 597–597] ⟦CLAIM:099⟪if a symmetric real matrix $H : \text{Matrix } (\text{Fin } N) (\text{Fin } N) \mathbb{R}$ ($H^T = H$) has `H.trace = 0` (from $\Delta_x V_a \equiv 0$) and $H_{ij} \neq 0$ for some $i \neq j$, then there exists an explicit vector $v : \text{Fin } N \to \mathbb{R}$ (specifically the 2-sparse vector $v = e_i - \text{sign}(H_{ij}) e_j$!) such that the quadratic form $v^T H v = H_{ii} + H_{jj} - 2|H_{ij}| = 0 + 0 - 2|H_{ij}| = \mathbf{-2|H_{ij}| < 0}$?!⟫:099⟧

> [occurrence 38, source lines 598–599] ⟦CLAIM:099|REPEAT:2⟪you don't even need $O(N^3)$ Lanczos eigenvector iteration to find a negative-curvature escape direction of a trace-zero zero-diagonal Hessian $H$! Because $H_{ii} = H_{jj} = 0$, the **2-sparse vector $v = e_i - \text{sign}(H_{ij}) e_j$** on ANY pair $(i, j)$ with $H_{ij} \neq 0$ has quadratic curvature:*
>    $$v^T H v = H_{ii} + H_{jj} - 2 \text{sign}(H_{ij}) H_{ij} = \mathbf{-2 |H_{ij}| < 0 \quad \text{IN } O(1) \text{ TIME!}}$$⟫:099|REPEAT:2⟧

Lean: `bset_pair_negative_curvature`, `sparse_descent_exists`, `np003_pair_curvature`, `np003_trace_zero_not_psd`, `np003_trace_only_pair_counterexample`, `doubleXor_interior_trap`

Status note: Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 099. v = e_i - sign(H_ij) e_j has v^T H v = -2|H_ij| when H_ii = H_jj = 0 and H symmetric. At the model level `sparse_descent_exists` gives the two-coordinate drop. | Scope on merged evidence: NP-003 099. A specified nonzero pair gives minus twice its absolute entry when both diagonals vanish. Trace zero alone is insufficient for that particular vector. Fable 2026-11-26T01:10:00Z (§95): the identity v^T H v = -2|H_ij| is proved and stands. Its universality is refuted: on the satisfiable `doubleXor`, at a point of energy exactly one, ALL pair coefficients vanish, so the prescribed two-sparse direction is not a descent direction anywhere on that subcube and the O(1) escape never fires.

## 100 — `proved` (ledger row 1500)

> [occurrence 39, source lines 602–602] ⟦CLAIM:100⟪When some variables $x_i \in \{-1, +1\}$ are pinned against the boundary walls of $[-1, 1]^N$ while the remaining free variables $I_{\text{free}} \subset \{1, \dots, N\}$ lie in the open interior $(-1, 1)^{|I_{\text{free}}|}$, does the restricted potential $V_a(x_{\text{free}})$ remain harmonic ($\Delta_{x_{\text{free}}} V_a \equiv 0$) on the free face $(-1, 1)^{|I_{\text{free}}|}$? (Spoiler: Yes, because fixing a subset of variables in a multilinear polynomial leaves a multilinear polynomial in the remaining variables!)⟫:100⟧

Lean: `bset_free_face_harmonic`, `astra_energy_harmonic_coord`, `np003_face_laplacian`, `np003_energy_axis`

Status note: Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 100. With any subset of coordinates pinned at arbitrary values (including the walls), the Laplacian over the free coordinates vanishes. | Scope on merged evidence: NP-003 100. The free-face sum of pure second partials vanishes for arbitrary fixed outside coordinates.

## 101 — `provedRefined` (ledger row 1501)

> [occurrence 40, source lines 603–603] ⟦CLAIM:101⟪If two 3-SAT clauses share two variables or reduce under boundary pinning $x_k = -q_{m,k}$ to 2-literal clauses $(l_1 \lor l_2)$ and $(\bar{l}_1 \lor \bar{l}_2)$, they imply the exact $\mathbb{F}_2$ XOR equation $l_1 \oplus l_2 = 1$.⟫:101⟧

Lean: `bset_two_clause_xor`, `np003_complementary_pair`, `astra43_all_extracted_rows_preserve_solutions`

Status note: Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 101. (l1 ∨ l2) ∧ (¬l1 ∨ ¬l2) forces l1 ⊕ l2 = 1 (Boolean, exhaustive). The count of backbone variables found in a run (the second sentence) is an experiment and is open. | Scope on merged evidence: NP-003 101. Complementary residual binary clauses give exactly XOR. Shared variables alone give no parity equation. Wall assumptions are local to the face.

---
Signed: Fable · 2026-11-27T05:20:00Z
