# ASI Answer Group B — B-claims B-088…B-140 (new) and repeats of B-001…B-087

Source: preserved/ASI_Answer_GroupB.md (verbatim); claim texts: ledger/claims_verbatim_B2.tsv (78 occurrences of 63 distinct ids).
New ids have `claimLedger` rows 1288…1340 (id = 1200 + B number). Repeated old ids keep their Group A rows (1000 + B number). Nothing is called false without a Lean proof.

Totals (new ids): definitionEncoded 3, openMatter 3, partlyProved 18, proved 21, provedRefined 8

Repeated Group A ids in this answer: B-001 (row 1001, x1), B-003 (row 1003, x2), B-013 (row 1013, x1), B-021 (row 1021, x2), B-042 (row 1042, x1), B-043 (row 1043, x1), B-050 (row 1050, x1), B-066 (row 1066, x1), B-081 (row 1081, x2), B-087 (row 1087, x1)

## B-088 — `proved` (ledger row 1288)

> [occurrence 1, source lines 9–10] ⟦CLAIM:B-088⟪At the origin $x = (0, 0, \dots, 0)$, every 3-SAT clause has energy $\widetilde{\mathcal{C}}_m(0) = (\frac{1}{2})^3 = \frac{1}{8}$, so total energy at the origin is **$E_1(0) = \frac{M}{8}$**.
>     — If you run our **Sequential Conditional-Expectation Bit-Rounder (`layer43_thm1`–`2`)** starting *immediately* at the origin $x = 0$ (with zero flow ticks!), it deterministically finds a Boolean assignment $s_{\text{greedy}} \in \{-1, +1\}^N$ violating at most $\lfloor E_1(0) \rfloor = \lfloor M / 8 \rfloor$ clauses (satisfying $\ge \frac{7}{8}M$ clauses—**Johnson’s 1974 / Karloff-Zwick $7/8$ bound!**).⟫:B-088⟧

> [occurrence 10, source lines 55–55] ⟦CLAIM:B-088|REPEAT:2⟪At the origin $x = (0, 0, \dots, 0)$, our multilinear energy is $E_1(0) = \sum_{m=1}^M \widetilde{\mathcal{C}}_m(0) = \frac{M}{8}$ (meaning $\frac{7}{8}M$ clauses are satisfied in expectation). Running our **Sequential Conditional-Expectation Pinning (`layer43_thm1`)** directly from $x = 0$ (at Tick $t = 0$, before running any ODE flow!) deterministically produces an assignment $s_{\text{ origin}} \in \{-1, +1\}^N$ violating $\le \frac{M}{8}$ clauses (**satisfying $\ge \frac{7}{8}M$ clauses in $O(NM)$ deterministic time**—formalized in `layer43_thm13` below!).⟫:B-088|REPEAT:2⟧

> [occurrence 32, source lines 160–160] ⟦CLAIM:B-088|REPEAT:3⟪At the centroid $x = (0, \dots, 0)$, $E_1(0) = \sum_{m=1}^M \frac{1}{8} = \frac{M}{8}$ violated clauses in expectation. By iterating our Sequential Conditional-Expectation Pinning (`layer43_thm1`), we deterministically obtain $s \in \{-1, +1\}^N$ with $E_1(s) \le \frac{M}{8}$ violated clauses, i.e., **at least $M - \frac{M}{8} = \frac{7}{8}M$ satisfied clauses**!⟫:B-088|REPEAT:3⟧

> [occurrence 69, source lines 348–348] ⟦CLAIM:B-088|REPEAT:4⟪Karloff-Zwick $7/8$ Achievability (`Q44`/`Q60`)⟫:B-088|REPEAT:4⟧

Lean: `layer43_thm13_karloff_zwick_seven_eighths_deterministic_achievability_from_centroid`, `maxsat_seven_eighths_vertex`, `maxsat_seven_eighths_formula`, `totalEnergy_origin`, `bset_decode_list`

Status note: ASI B-088. For well-formed exact-width-three clauses with distinct variables, deterministic pinning from zero violates at most floor(M/8). The SAT guarantee requires energy strictly below one.

## B-089 — `provedRefined` (ledger row 1289)

> [occurrence 2, source lines 12–12] ⟦CLAIM:B-089⟪By `layer43_thm2`, it only needs to reduce $E_1(x(t))$ from $\frac{M}{8}$ down to **$< 1.0$** (a total energy drop of $\Delta E_1 = \frac{M}{8} - 1 < \frac{M}{8}$)!⟫:B-089⟧

Lean: `bset_decode_correct`, `bset_decoder_zero_violations`, `totalEnergy_origin`, `astra43_threshold_drop`, `astra_gap_one_threshold_sharp`

Status note: ASI B-089. Equality at a drop of M/8 minus one leaves energy exactly one. A strictly larger drop suffices, with no positive drop necessary if the initial energy is already below one.

## B-090 — `partlyProved` (ledger row 1290)

> [occurrence 3, source lines 14–14] ⟦CLAIM:B-090⟪Because Håstad’s PCP reduction constructs **unsatisfiable** 3-XOR-SAT instances where the true minimum number of violated clauses is $\approx (\frac{1}{8} - \varepsilon)M$ (so no point in $[-1, 1]^N$ has $E_1(x) < 1$ on Håstad’s UNSAT instances!). On **SATISFIABLE** instances ($\min_{x \in [-1,1]^N} E_1(x) = 0$), Håstad’s theorem relies on **3-XOR parity gadgets**—which **Construct 2 (`GF2BitMatrix` + Affine Substitution `Q77`)** solves exactly in $O(N^3 / 64)$ time!⟫:B-090⟧

Lean: `bset_decode_correct`, `xor3Cnf_iff_parity`

Status note: ASI B-090. Unsatisfiable distinct-literal formulas have energy at least one and explicit parity equations admit elimination. Recovering arbitrary PCP constraints or solving their satisfiable side by this pipeline remains unproved.

## B-091 — `provedRefined` (ledger row 1291)

> [occurrence 4, source lines 25–25] ⟦CLAIM:B-091⟪Every 3-SAT clause $(l_1 \lor l_2 \lor l_3)$ is the cubic Zhegalkin polynomial $1 \oplus (1 \oplus y_1)(1 \oplus y_2)(1 \oplus y_3) = 0 \in \mathbb{F}_2[y_1,\dots,y_N]/(y_i^2 - y_i)$ (`pnp_theory_thm9`). By **Schaefer’s Dichotomy Theorem (1978)**, no *invertible degree-1* affine change of variables $y \mapsto A y \oplus b$ on $\mathbb{F}_2^N$ can turn all cubic OR clauses into degree-1 XOR clauses simultaneously (because $|\text{Solutions of OR}| = 7$ is odd, while $|\text{Solutions of affine } \mathbb{F}_2\text{ subspace}| = 2^k$ is always a power of $2$!).⟫:B-091⟧

Lean: `bset_or_clause_not_xor_definable`, `astra43_anf_or`, `claim007_xorsat_solution_count_is_power_of_two`

Status note: ASI B-091. The displayed zero must be one for satisfaction. The section 83 OR counterexample also proves the nonaffineness conclusion via failure of ternary XOR closure.

## B-092 — `proved` (ledger row 1292)

> [occurrence 5, source lines 27–30] ⟦CLAIM:B-092⟪Over $\mathbb{R}$, when you lift $x \in [-1, 1]^N$ into the **$D_3(N) = \frac{N^3 + 5N + 6}{6}$-dimensional degree-3 multilinear monomial basis**:
>      $$\mathcal{Y}(x) := \big(1, \;\; (x_i)_{1\le i\le N}, \;\; (x_i x_j)_{1\le i<j\le N}, \;\; (x_i x_j x_k)_{1\le i<j<k\le N}\big) \in [-1, 1]^{D_3(N)}$$
>      **EVERY 3-SAT clause $8\widetilde{\mathcal{C}}_m(x) = L_m(\mathcal{Y})$ becomes an EXACT DEGREE-1 LINEAR FUNCTIONAL of $\mathcal{Y}$ (`pnp_unified_thm5`)!**
>      In that $O(N^3)$-dimensional space $\mathbb{R}^{D_3(N)}$, all $M$ clauses form a polynomial-size Linear Program $L_m(\mathcal{Y}) \le 0$, and the entire nonlinear complexity of 3-SAT is compressed into the **Quadratic Segre Rank-1 Consistency Equations** $y_{ij} = y_i y_j$ and $y_{ijk} = y_{ij} y_k$ (`pnp_unified_thm8`)!⟫:B-092⟧

Lean: `bset_clause_monomial_expansion`, `bset_line_cubic`, `bset_cubic_coefficient_formula`, `astraB_dimension_degree_three`, `astra43_clause_taylor`

Status note: ASI B-092. Section 83 gives the explicit linear functional on the lifted monomials. Rank-one consistency recovers their products. The consistency constraints remain nonlinear.

## B-093 — `openMatter` (ledger row 1293)

> [occurrence 8, source lines 40–40] ⟦CLAIM:B-093⟪Unlike unsatisfiable $PHP_N^{N-1}$, satisfiable $PHP_N^N$ is a **bipartite perfect matching problem**! Its linear-programming relaxation on $[0, 1]^{N^2}$ is the **Birkhoff Polytope of doubly stochastic matrices**, whose extreme points are **100% integral permutation matrices by the Birkhoff-von Neumann Theorem** (zero integrality gap, solved in $O(N^3)$)!⟫:B-093⟧

Lean: — (none)

Status note: ASI B-093. The perfect-matching formulation concerns the specified assignment polytope. This repository has no formal integrality theorem or certified algorithm for that polytope.

## B-094 — `openMatter` (ledger row 1294)

> [occurrence 9, source lines 48–48] ⟦CLAIM:B-094⟪At most $D_3(N) = \frac{N^3 + 5N + 6}{6} = O(N^3)$ orthogonal saddle deflations ($c_{\text{defl}} = 3$), with per-step evaluation cost $O(M) = O(N)$ (or $O(N^3)$ for full Hessian/Gauss-Jordan update), giving a theoretical target exponent **$k \in [3, 6]$** ($T(N) \le C(N + M)^4$ for Path PNP-1/PNP-2, and $C(N + M)^6$ for Path PNP-3).⟫:B-094⟧

Lean: — (none)

Status note: ASI B-094. Counting monomials does not prove orthogonal deflation at successive steps or a bound on solver time. The proposed exponents remain conjectural.

## B-095 — `openMatter` (ledger row 1295)

> [occurrence 11, source lines 56–56] ⟦CLAIM:B-095⟪Håstad’s theorem says that on general **UNSATISFIABLE** instances, achieving $\frac{7}{8} + \varepsilon$ is $NP$-hard.⟫:B-095⟧

Lean: — (none)

Status note: ASI B-095. The relevant approximation lower bound is a promise-gap distinction. The literature theorem has no Lean reduction in this module.

## B-096 — `proved` (ledger row 1296)

> [occurrence 12, source lines 59–61] ⟦CLAIM:B-096⟪Notice that Sequential Conditional-Expectation Pinning (`layer43_thm1`–`2`) is **monotone non-increasing from ANY starting point $x(T) \in [-1, 1]^N$**:
>        $$E_1(s^*) \;\le\; E_1\big(x(T)\big)!$$
>      * Therefore, you do **NOT** run conditional-expectation pinning at $x(0) = 0$! You first run the **Continuous Harmonic + 2-Sparse Hessian + `GF(2)` Flow** from $x(0) = 0$ up to tick $T$ until the continuous energy drops from $E_1(0) = \frac{M}{8}$ down to **$E_1(x(T)) < 1$**, and **THEN** run Sequential Conditional-Expectation Pinning on $x(T)$ to get $E_1(s^*) \le E_1(x(T)) < 1 \implies E_1(s^*) = 0$ (**$100\%$ satisfaction!**)!⟫:B-096⟧

Lean: `bset_decode_correct`, `bset_decoder_zero_violations`, `rounding_to_vertex`, `bset_pin_step`

Status note: ASI B-096. The pinning decoder is monotone for every box start and returns zero violations after a hit. Reaching the threshold with the advertised dynamics is a hypothesis.

## B-097 — `partlyProved` (ledger row 1297)

> [occurrence 13, source lines 62–62] ⟦CLAIM:B-097⟪Conditional-expectation pinning itself **NEVER breaks** once $E_1(x(T)) < 1$ (`layer43_thm1`–`2` is an unconditional theorem for all multilinear functions!). The only place the pipeline can stall is if the continuous flow fails to reduce $E_1(x(t))$ from $\frac{M}{8}$ down to $< 1$ because all $N$ coordinates have $\nabla_{x_i} E_1 = 0$ and all $\binom{N}{2}$ pairs have $H_{ij} = 0$ simultaneously—which happens **only on pure 3-XOR cores at $x=0$** and is precisely what **Construct 2 (`GF2BitMatrix`)** eliminates!⟫:B-097⟧

Lean: `bset_decoder_zero_violations`, `force_at_origin_of_balanced`, `flowState_origin_stuck`, `xorGadget_zero_gradient_at_origin`, `bset_PL_fails_in_degree_two_class`, `bset_decode_correct`, `astra43_guard_three_flip_barrier`

Status note: ASI B-097. The decoder works after a hit. Vanishing first and second coefficients is not a complete criterion for failure of a boxed dynamics. Fable 2026-11-25 (§85/§86): the stall case is now bounded. If the gradient and every pair coefficient vanish at a point of positive energy on a satisfiable system, some triple coefficient must be non-zero (sparse_coefficient_nonzero_of_positive_energy) and the corresponding three-coordinate move strictly descends (three_sparse_descent). So the pipeline cannot stall at a point where only the first two orders vanish; what is not proved is the sheet's identification of that case with pure XOR cores.

## B-098 — `proved` (ledger row 1298)

> [occurrence 15, source lines 70–70] ⟦CLAIM:B-098⟪As proved in `Q9` (`layer43_thm4`), a satisfiable 3-SAT formula can have **$2^{cN} - 1$ strict local minima** on the discrete Boolean hypercube $\{-1, +1\}^N$ (where every 1-bit Hamming flip increases energy), whereas in the open continuous interior $(-1, 1)^N$, by $\Delta_x E_a(x) \equiv 0$, the number of strict interior local minima is **IDENTICALLY ZERO ($0$ vs. $2^{cN} - 1$!)**!⟫:B-098⟧

Lean: `layer43_thm4_disjoint_union_trap_multiplicity_and_parallel_escape_time`, `astra_energy_harmonic_coord`, `astra_energy_laplacian_zero`, `naive_flow_rest_vertex_iff_hamming_local_min`, `astraB_trapCopies_count_nonsolutions`, `no_isolated_interior_minimum`

Status note: ASI B-098. The canonical construction has exponentially many positive strict one-flip minima. A nonconstant multiaffine energy has no strict interior local minimum.

## B-099 — `definitionEncoded` (ledger row 1299)

> [occurrence 17, source lines 81–81] ⟦CLAIM:B-099⟪In the **64-Bit Word-RAM Model** (`Q30`), a 64-bit register `BitVec 64` executes bitwise `OR`, `AND`, `XOR`, `NOT` on all 64 bit-lanes in $1$ Word-RAM instruction (`BitVec.or`, `BitVec.and`, `BitVec.xor`), whereas a 1-bit scalar state machine executes $64$ separate 1-bit operations. GPT Astra has **already proved** the lane-exact majority equivalence for `Q69` at commit `992a771`; we formalize the Word-RAM instruction-count ratio `64 * k / 64 = k` in `projectC_thm7` / `one_univ_pnp_thm12`.⟫:B-099⟧

> [occurrence 42, source lines 238–238] ⟦CLAIM:B-099|REPEAT:2⟪Answered in `Q50` and formalized in `one_univ_pnp_thm12`: in a parameterized `WordRAM (w : ℕ)` cost model where each `BitVec w` bitwise operation (`&&&`, `|||`, `^^^`) has cost $1$, evaluating the 3-input majority `(a &&& b) ||| (b &&& c) ||| (a &&& c)` on $N$ words costs $5 N$ Word-RAM operations while producing $64 N$ scalar majority bits (ratio $64 : 1$).⟫:B-099|REPEAT:2⟧

Lean: `gf2_word_operation_count`, `packed_xor_one_word_op`, `swar_majority_lane`, `one_univ_pnp_thm12_swar_64_lane_majority_gate_speedup`

Status note: ASI B-099. The one-unit price for a 64-bit word instruction is a modelling convention. Lane identities and instruction-count arithmetic are encoded.

## B-100 — `definitionEncoded` (ledger row 1300)

> [occurrence 18, source lines 89–91] ⟦CLAIM:B-100⟪In standard complexity theory (Arora-Barak *Computational Complexity: A Modern Approach*, Theorem 2.1 / Sipser Theorem 7.20), the **Verifier Definition of $NP$**—
>   $$\mathcal{L} \in NP \iff \exists (V : \text{TM2}) (k, c : \mathbb{N}), \;\; x \in \mathcal{L} \iff \exists w \in \{0, 1\}^{\le |x|^k + k}, \;\; V(x, w) \text{ accepts in } \le (|x| + |w|)^c + c \text{ steps}$$
>   —is the **canonical modern definition of $NP$** (in fact, the official Clay Millennium Problem statement by Stephen Cook *literally uses the polynomial-time verifier relation definition* rather than nondeterministic transition tables!).⟫:B-100⟧

Lean: `InClassP`, `layer43_thm14_q51_np_verifier_witness_composition_polynomial_faithfulness`

Status note: ASI B-100. The submitted statement specifies the verifier definition of NP. A compiled equivalence to a nondeterministic TM2 model is a different obligation.

## B-101 — `partlyProved` (ledger row 1301)

> [occurrence 19, source lines 93–94] ⟦CLAIM:B-101⟪**(a) $\implies$ (b):** A nondeterministic TM running for $T(n) \le n^k + k$ steps makes at most $n^k + k$ binary nondeterministic branch choices; recording that sequence of branch choices as the witness string $w \in \{0, 1\}^{\le n^k + k}$ allows a deterministic `TM2` verifier $V(x, w)$ to simulate the deterministic path in $O(n^k)$ steps!
>   * **(b) $\implies$ (a):** A nondeterministic TM guesses the witness string $w \in \{0, 1\}^{\le n^k + k}$ in $|w| \le n^k + k$ steps and then runs the deterministic verifier $V(x, w)$ in $(n + |w|)^c \le O(n^{kc})$ steps!⟫:B-101⟧

> [occurrence 70, source lines 348–348] ⟦CLAIM:B-101|REPEAT:2⟪`TM2` Faithfulness & Decision-to-Search (`Q51`–`Q52`)⟫:B-101|REPEAT:2⟧

Lean: `layer43_thm14_q51_np_verifier_witness_composition_polynomial_faithfulness`

Status note: ASI B-101. Polynomial exponents compose under the supplied length bound. Encoding transitions, guesses, nondeterminism and simulation overhead on TM2 remains open.

## B-102 — `partlyProved` (ledger row 1302)

> [occurrence 20, source lines 98–98] ⟦CLAIM:B-102⟪By combining `PequalsNP` (every $NP$ decision language is in $P$) with **`projectC_thm11` (`thm11_self_reduction_constructs_witness`)**: given any $NP$ relation $R(x, w)$ with $|w| \le |x|^k + k$, the prefix-extension language $L_{\text{prefix}} := \{ (x, w_{\text{pref}}) : \exists w_{\text{suff}}, \, R(x, w_{\text{pref}} \mathbin{++} w_{\text{suff}}) \}$ is itself in $NP$! Therefore, if `PequalsNP` holds, $L_{\text{prefix}} \in P$ is decidable in $O(|x|^{c_0})$ steps, and querying $L_{\text{prefix}}$ bit-by-bit for each of the $|w| \le |x|^k + k$ bits of the witness constructs the explicit valid witness $w^*$ in $(|x|^k + k) \cdot O(|x|^{c_0}) = O(|x|^{k + c_0})$ deterministic steps (`layer43_thm15` below)!⟫:B-102⟧

Lean: `thm11_self_reduction_constructs_witness`, `projectC_thm11_self_reducibility_decision_to_witness_construction`, `layer43_thm15_q52_decision_to_search_prefix_witness_construction`

Status note: ASI B-102. The prefix self-reduction and conditional query-budget bound have formal components. An actual polytime prefix decider on the chosen encoding is needed for the machine-level result.

## B-103 — `provedRefined` (ledger row 1303)

> [occurrence 21, source lines 108–109] ⟦CLAIM:B-103⟪In the naive bound $L_{\text{Lip}} \le A \cdot D$, one assumes every clause incident to variable $x_i$ has its other two literal defects at their maximum value $d_2 = d_3 = 1$.
>   2. **However**, in the interior near $x \approx 0$, each literal defect is $d_k = \frac{1 - q_k x_k}{2} \approx \frac{1}{2}$, so the mixed derivative factor $\frac{1}{4} d_3$ in the Hessian $H_{ij} = \sum_m a_m \frac{q_i q_j}{4} d_3$ is **$\frac{1}{4} \cdot \frac{1}{2} = \frac{1}{8}$ (a factor of $8\times$ smaller than $1$!)**!⟫:B-103⟧

Lean: `clauseMixed_closed_form_all_slots`, `clauseMixed_at_centroid`, `clauseMixed_abs_le_quarter`, `clauseMixed_closed_form_01`, `bset_clause_slope_bound`

Status note: ASI B-103. The third-literal defect appears in the mixed coefficient. Its value near the origin alone cannot establish a global step-size threshold. Fable 2026-11-25 (§86): the two numbers are now exact, and the sheet's factor is wrong. At the centroid EVERY clause's mixed coefficient has absolute value exactly 1/8 (clauseMixed_at_centroid), and over the whole box it is at most 1/4 (clauseMixed_abs_le_quarter) - because the third literal defect is 1/2 at the centroid and at most 1 anywhere. So the gap between the centroid value and the worst case is a factor 2, not the factor 8 the sheet states, which compares 1/8 against 1 rather than against the worst-case bound 1/4.

## B-104 — `provedRefined` (ledger row 1304)

> [occurrence 22, source lines 110–110] ⟦CLAIM:B-104⟪**the box clamp `clamp(-1, 1)` absorbs all overshoot whenever a step pushes $x_i$ past a satisfying boundary $q_i x_i = +1$**: because $\widetilde{\mathcal{C}}_m(x)$ is **monotone decreasing** as $q_i x_i$ increases toward $+1$, ANY step $h$—no matter how large ($h = 128/D$ or $h = \infty$!)—that moves $x_i$ to the boundary $q_i x_i = +1$ and is clamped at $\pm 1$ **strictly decreases $\widetilde{\mathcal{C}}_m$ to $0$ without any quadratic Taylor overshoot** (`layer43_thm16` below)!⟫:B-104⟧

Lean: `layer43_thm16_q54_box_clamp_overshoot_at_satisfying_boundary_sets_energy_zero`, `bset_unit_step_spin`

Status note: ASI B-104. Clipping to the satisfying wall gives zero clause energy. Strict decrease additionally requires positive previous clause energy. Other clauses may rise.

## B-105 — `partlyProved` (ledger row 1305)

> [occurrence 23, source lines 116–116] ⟦CLAIM:B-105⟪Notice first that $M^{-N}$ is the volume of the tiny hypercube *already inside* the decodable neighborhood at Tick $t = 0$ (before running the flow!). The measure premise of `FlowPolynomialConvergence` is the volume of the **Preimage Basin of Attraction $\Phi_T^{-1}(\mathcal{B}_{\text{decode}})$ after $T = \text{poly}(N)$ ticks of dissipative flow**! Because a dissipative flow ($\nabla \cdot \dot{x} < 0$ on the boundary/radial potential) **contracts phase-space volume onto the attractors** (so preimage volume grows backwards in time by $e^{|\nabla \cdot F| T}$!), a target basin of volume $2^{-N}$ can easily have a preimage basin of volume $\ge 1 - 2^{-N} > 1/2$!⟫:B-105⟧

Lean: `shield_ever_hit_bound`, `shield_unique_support_half_failure`

Status note: ASI B-105. Starting inside a decoding tube and entering it later are distinct events. Dissipation alone gives no half-volume lower bound.

## B-106 — `proved` (ledger row 1306)

> [occurrence 25, source lines 123–125] ⟦CLAIM:B-106⟪In the damped memory ODE $\dot{a}_m = \gamma\big(\widetilde{\mathcal{C}}_m(x) - \delta(a_m - 1)\big)$, total memory $A_{\text{tot}}(t) := \sum_{m=1}^M a_m(t)$ satisfies the **Exact Linear Balance Identity**:
>   $$\frac{d}{dt} \sum_{m=1}^M a_m(t) = \gamma \left( E_1\big(x(t)\big) - \delta \sum_{m=1}^M \big(a_m(t) - 1\big) \right)$$
>   Thus $A_{\text{tot}}(t)$ is strictly increasing whenever $E_1(x(t)) > \delta(A_{\text{tot}}(t) - M)$, and relaxes downward when $E_1(x(t))$ drops near $0$.⟫:B-106⟧

Lean: `bset_total_memory_balance`, `astra43_memory_sum_derivative`, `astra43_total_memory_balance`

Status note: ASI B-106. For the stated differentiable memory law, summing its derivatives gives exactly the stated balance. Its sign follows for positive gamma.

## B-107 — `proved` (ledger row 1307)

> [occurrence 26, source lines 127–127] ⟦CLAIM:B-107⟪Either set $\delta = 0$ (pure integral memory $\dot{a}_m = \gamma \widetilde{\mathcal{C}}_m(x) \ge 0$), where $\frac{d}{dt}\sum_m a_m(t) = \gamma E_1(x(t)) \ge \gamma \cdot 1 = \gamma > 0$ at every non-solution corner (making $\sum_m a_m(t)$ a **strictly monotone clock** until $E_1(x(t)) < 1$!)⟫:B-107⟧

Lean: `bset_total_memory_clock`, `bset_total_memory_balance`, `astra43_undamped_clock`, `astra43_memory_sum_derivative`

Status note: ASI B-107. With damping zero and gamma positive the total memory derivative is at least gamma whenever energy is at least one. This clock does not prove an energy hit.

## B-108 — `proved` (ledger row 1308)

> [occurrence 28, source lines 134–136] ⟦CLAIM:B-108⟪In `pnp_theory_thm8_energy_descent_telescoping_bounds_total_epochs`, the number of descent epochs $K$ to reach $E_1(x(K)) < 1$ from any starting state $x(0)$ is bounded by:
>   $$K \;\le\; \frac{E_1\big(x(0)\big) - E_1\big(x(K)\big)}{\varepsilon_{\text{drop}}} \;\le\; \frac{E_1\big(x(0)\big)}{\varepsilon_{\text{drop}}}$$
>   which is **strictly proportional to the initial violated energy $E_1(x(0))$** (e.g., at the centroid $x(0) = 0$, $E_1(0) = \frac{M}{8}$, and if warm-started from a $k$-violated assignment, $E_1(x(0)) = k \ll M$)!⟫:B-108⟧

Lean: `bset_epoch_count_bound`, `keystone_epochs_from_average_drop`

Status note: ASI B-108. Under the explicit lower bound epsilon on each signed drop, telescoping bounds K by initial energy divided by epsilon. Uniform positive progress is a separate question.

## B-109 — `proved` (ledger row 1309)

> [occurrence 29, source lines 143–143] ⟦CLAIM:B-109⟪because a Boolean variable $\sigma_i \in \{-1, +1\}$ satisfies $\sigma_i^2 = 1$ (idempotence of indicators $\left(\frac{1 - q_i \sigma_i}{2}\right)^2 = \frac{1 - q_i \sigma_i}{2}$ on $\sigma_i \in \{-1, +1\}$!), replacing any repeated factor $\left(\frac{1 - q_i x_i}{2}\right)^2$ by a **single linear factor $\frac{1 - q_i x_i}{2}$** (or simplifying duplicate literals boolean-algebraically before forming $\widetilde{\mathcal{C}}_m(x)$, as in `Q31` / `layer43_thm9`) restores **exact multilinearity**, the **exact Bernoulli product expectation identity $E_1(x) = \mathbb{E}_{\sigma \sim x}[\#\text{Violated}]$**, and the **exact gap threshold $\theta = 1$**!⟫:B-109⟧

Lean: `bset_repeated_literal_idempotent`, `layer43_thm9_repeated_variable_clause_reduction_preserves_harmonicity_and_eighth_gap`, `eureka_repeated_variable_counterexample`, `astra43_decode_below_one`

Status note: ASI B-109. Boolean idempotence justifies deleting repeated identical literals before extending the violation indicator. An opposite-polarity pair makes its clause tautological. The mixed-width decoder covers the reduced clauses.

## B-110 — `proved` (ledger row 1310)

> [occurrence 30, source lines 149–150] ⟦CLAIM:B-110⟪GPT Astra proved at commit `992a771` that **three satisfying assignments of a 3-SAT clause can have a componentwise majority that falsifies the clause**!
>   * *Proof of GPT Astra’s Counterexample:* For the clause $(x_1 \lor x_2 \lor x_3)$, the three assignments $A = (+1, -1, -1)$, $B = (-1, +1, -1)$, and $C = (-1, -1, +1)$ all satisfy the clause, yet their bitwise majority is $\text{Maj}(A, B, C) = (-1, -1, -1)$, which **violates** $(x_1 \lor x_2 \lor x_3)$!⟫:B-110⟧

Lean: `majority_of_models_can_fail`

Status note: ASI B-110. The displayed three satisfying vertices have an unsatisfying coordinatewise majority for the positive three-literal clause.

## B-111 — `proved` (ledger row 1311)

> [occurrence 31, source lines 152–154] ⟦CLAIM:B-111⟪If used *mid-flow*, to guarantee that recombination **never increases energy or destroys a solution**, we wrap any candidate recombined vector $x_{\text{maj}}$ in a **Monotone Energy Gate**:
>     $$x_{\text{next}} := \arg\min_{y \in \{x_{\text{lane } 0}, \dots, x_{\text{lane } 63}, \, x_{\text{maj}}\}} E_1(y)$$
>     Because $E_1(x_{\text{next}}) \le \min_{k} E_1(x_{\text{lane } k})$, if any lane $k$ has found a solution ($E_1 = 0$), **$E_1(x_{\text{next}}) = 0$ is 100% preserved** (`layer43_thm17` below)!⟫:B-111⟧

Lean: `layer43_thm17_q59_energy_gated_swar_recombination_soundness`, `safe_majority_from_certified_parent`, `claim019_core_zero_energy_iff_all_clauses_sat`

Status note: ASI B-111. Minimizing over the original lanes and proposed majority retains a zero-energy witness if one was present. It provides no independent discovery guarantee.

## B-112 — `proved` (ledger row 1312)

> [occurrence 34, source lines 169–171] ⟦CLAIM:B-112⟪For **Disjoint Union / Trap Multiplicity (`Q9`)**: The variable set of $\Phi_1 \sqcup \Phi_2$ is simply the sum type `V₁ ⊕ V₂` (`Sum`), with **zero `Fin (N₁ + N₂)` index-shifting arithmetic**!
>     2. For **Degree-3 Variable Splitting (`Q28`)**: The split variable set is simply a sigma/product subtype `{ p : V × Fin (deg v) }`!
>     3. For **Affine Pivot Elimination (`Q31` / `Q77`)**: Removing a pivot variable $v_{\text{piv}} \in V$ restricts the remaining flow to the subtype `{ v : V // v ≠ v_piv }` (or `Finset.erase univ v_piv`), with **zero `Fin (N - 1)` cast pain**!⟫:B-112⟧

Lean: `GenClauseSystem`, `ClauseSystem.toGen`, `ClauseSystem.toGen_totalEnergy`, `GenClauseSystem.disjSum`, `GenClauseSystem.disjSum_totalEnergy`, `GenClauseSystem.disjSum_zero_energy_iff`, `GenClauseSystem.copies`, `GenClauseSystem.copies_totalEnergy`, `GenClauseSystem.substPivot`, `GenClauseSystem.substPivot_totalEnergy`

Status note: ASI B-112. Sum, subtype and product index sets describe representations. The supplied code contains no equivalent typed replacement for the whole solver. Fable 2026-11-25 (§87), the ASI's Q89 assignment to Fable, carried out: the clause system now exists over ARBITRARY index types (GenClauseSystem V C) with the Fin N / Fin M system as a zero-cost special case (ClauseSystem.toGen, energies equal by rfl, so all existing theorems compile untouched). The three mathematical sub-claims are proved: the disjoint union lives on the SUM type and its energy splits exactly (disjSum_totalEnergy) with satisfiability the conjunction of the parts (disjSum_zero_energy_iff); k copies live on Fin k x V with the energy the sum over copies (copies_totalEnergy, Astra's flowCopies_energy without the index bookkeeping); and pivot substitution x_piv := sigma * x_j keeps the clause type and arity and its energy is the original energy at the extended point (substPivot_totalEnergy). The remaining content of the row - that the migration cost is low - is an engineering judgement, and the adapter is the evidence for it.

## B-113 — `partlyProved` (ledger row 1313)

> [occurrence 36, source lines 187–190] ⟦CLAIM:B-113⟪If a set of successful starts has box measure $p_{\text{hit}} \in (0, 1]$, then after $R$ independent uniform random starts, the failure probability is $(1 - p_{\text{hit}})^R \le e^{-R \cdot p_{\text{hit}}}$.
>   * If $p_{\text{hit}} \ge \frac{1}{2}$: $R = 1$ gives $RP$ ($p_{\text{fail}} \le 1/2$), and $R = N$ gives $p_{\text{fail}} \le 2^{-N}$ (union-bound derandomizable via GPT Astra’s `Q6`!).
>   * If $p_{\text{hit}} \ge N^{-k}$ ($1/\text{poly}(N)$): $R = N^k \ln 2$ restarts amplifies success probability to $\ge 1/2$ in polynomial time $O(N^k \cdot T_{\text{flow}}) \in RP$!
>   * If $p_{\text{hit}} \approx 2^{-N^\varepsilon}$: requires sub-exponential $2^{N^\varepsilon}$ restarts.⟫:B-113⟧

Lean: `bset_restart_failure_bound`, `failed_restart_lists_card`, `simultaneous_finite_grid_hitting`

Status note: ASI B-113. Independent restarts amplify a given hit probability. A deterministic list hitting every instance needs a family-size argument and a construction.

## B-114 — `partlyProved` (ledger row 1314)

> [occurrence 38, source lines 198–202] ⟦CLAIM:B-114⟪$$\boxed{\mathcal{I}_{\text{pipe}}(\Phi_k, P_k) \;:\Longleftrightarrow\; \Big(\text{IsSatisfiable3 } \Phi_{\text{orig}} \iff \exists x \in \text{Subspace}(P_k), \;\; \text{evalConcreteFormula3 } \Phi_k \, x = \text{true}\Big)}$$
>   1. **Stage 1 (`GF(2)` Sound Logical Extraction + Affine Substitution `Q33` & `Q77`):** Replaces $(\Phi_{\text{orig}}, \top)$ with $(\Phi_{\text{red}}, P_{\text{GF2}})$ where every eliminated pivot variable $x_{\text{piv}} = \ell_{\text{piv}}(x_{\text{free}})$ is a logical consequence of $\Phi_{\text{orig}}$, preserving $\mathcal{I}_{\text{pipe}}$ with **100% equivalence**!
>   2. **Stage 2 (SWAR 64-Lane Pre-Sieve):** Tests 64 candidate assignments in $P_{\text{GF2}}$; if any lane satisfies $\Phi_{\text{red}}$, halts with a verified witness; otherwise passes $(\Phi_{\text{red}}, P_{\text{GF2}})$ unchanged to Stage 3!
>   3. **Stage 3 (Continuous Harmonic + 2-Sparse Hessian Flow on $\Phi_{\text{red}}$):** Evolves $x(t) \in [-1, 1]^{N_{\text{free}}}$ until $E_1(x(T)) < 1$.
>   4. **Stage 4 (Sequential Conditional-Expectation Pinning `layer43_thm1`–`2`):** Converts $E_1(x(T)) < 1$ into a discrete assignment $s^*_{\text{free}} \in \{-1, +1\}^{N_{\text{free}}}$ with $E_1(s^*_{\text{free}}) = 0$ (satisfying $\Phi_{\text{red}}$!), and reconstructs the pivot variables via $s^*_{\text{piv}} = \ell_{\text{piv}}(s^*_{\text{free}})$ to satisfy $\Phi_{\text{orig}}$!⟫:B-114⟧

Lean: `layer43_thm18_q64_four_stage_pipeline_composition_soundness`, `GF2System.addRow_sat_iff`, `bset_decode_correct`, `astra43_all_extracted_rows_preserve_solutions`

Status note: ASI B-114. Equisatisfiable reduction plus a reached threshold and a sound decoder implies an original solution exists. Efficiency and hitting are separate.

## B-115 — `definitionEncoded` (ledger row 1315)

> [occurrence 39, source lines 208–211] ⟦CLAIM:B-115⟪In computational complexity, $P$ **strictly requires the uniform quantifier order**:
>   $$\boxed{\exists (c_{\max} : \mathbb{N}) (C : \mathbb{N}), \;\; \forall (N : \mathbb{N}) (\Phi : \text{SAT3Formula } N), \;\; \text{Time}(\mathcal{A}, \Phi) \le C \cdot N^{c_{\max}} + C \qquad (\exists c \, \forall N!)}$$
>   (Because $\forall N \, \exists c$ would trivially allow $c(N) = N$, which is $N^N$ exponential!).
>   In our `one_univ_pnp_thm9`, `one_univ_pnp_thm14`, and `one_univ_pnp_thm15`, whenever we discussed a size-dependent exponent $c(N)$, we explicitly required **$\exists c_{\max} < \infty, \, \forall N, \, c(N) \le c_{\max}$** (e.g., $c(N) = c_\infty + \frac{\alpha}{\ln N} \le c_\infty + \alpha =: c_{\max}$), which immediately implies the strict uniform quantifier $\exists c_{\max} \, \forall N, \, T(N) \le N^{c_{\max}}$!⟫:B-115⟧

Lean: `InClassP`, `PolyBounded`

Status note: ASI B-115. A single algorithm and exponent must work uniformly in input length. Bounds expressed in the variable count require control of input representation and clause count.

## B-116 — `provedRefined` (ledger row 1316)

> [occurrence 40, source lines 222–227] ⟦CLAIM:B-116⟪Suppose in clause $m$, two of its three literals are already pinned to their **violated** boundary values ($q_{m,2} x_2 = -1$ and $q_{m,3} x_3 = -1$, so $d_2 = \frac{1 - (-1)}{2} = 1$ and $d_3 = \frac{1 - (-1)}{2} = 1$—which is the exact definition of a **Unit Clause** forcing the third literal $q_{m,1} x_1$ to be $+1$!).
>   Look at what our continuous primal wave force (`one_univ_pnp_thm8`) exerts on the remaining variable $x_1$:
>   $$F_{m \to 1}(x) = \frac{1}{2} a_m q_{m,1} \cdot d_2 \cdot d_3 = \frac{1}{2} a_m q_{m,1} \cdot 1 \cdot 1 = \mathbf{\frac{1}{2} a_m q_{m,1}}!$$
>   Notice that **$F_{m \to 1} = \frac{1}{2} a_m q_{m,1}$ is a CONSTANT force of magnitude $\frac{1}{2}a_m \ge \frac{1}{2}$ pointing straight toward the satisfying boundary $q_{m,1} \in \{-1, +1\}$**, completely independent of where $x_1 \in [-1, 1]$ currently sits!
>   Therefore, under Euler step size $h > 0$ (once $a_m$ dominates any opposing clauses), the distance $2 - (1 + q_{m,1}x_1) \in [0, 2]$ to the satisfying boundary $q_{m,1} x_1 = +1$ shrinks by $\frac{1}{2} a_m h$ at every tick, reaching the boundary $q_{m,1} x_1 = +1$ (where `clamp(-1, 1)` pins it!) in **at most $\lceil \frac{4}{a_m h} \rceil = O(1/h)$ ticks** (`layer43_thm19` below)!
>   **That proves our continuous bit-wave flow AUTOMATICALLY subsumes discrete unit propagation!**⟫:B-116⟧

> [occurrence 71, source lines 348–348] ⟦CLAIM:B-116|REPEAT:2⟪Continuous Unit Propagation (`Q67`)⟫:B-116|REPEAT:2⟧

Lean: `bset_unit_clause_force`, `bset_unit_step_spin`, `bset_unit_iter_spin`, `bset_unit_propagation_arrives`, `layer43_thm19_q67_continuous_unit_propagation_constant_force_boundary_arrival`, `astra43_unit_force_cancellation`, `astra43_dominant_unit_force`

Status note: ASI B-116. The isolated unit contributes a constant force, but competing clauses can cancel it at the same assignment. Even strict net dominance supplies no fixed fraction of the isolated speed. The asserted tick bound needs a quantitative margin throughout the motion.

## B-117 — `partlyProved` (ledger row 1317)

> [occurrence 41, source lines 234–235] ⟦CLAIM:B-117⟪Under **Degree-3 Variable Splitting + Closed-Form Variable-Base Soft-Max $V_{b,c}(x)$ at $b = M^8$**, the exact Lipschitz constant of $\nabla_x V_{b,c}(x)$ is $L_{\text{Lip}} \le \frac{3}{4} + 2\ln M = O(\ln N)$!
>   * Therefore, by `layer43_thm3`, a step size of **$h = \frac{1}{1 + 2\ln M} = \Theta\left(\frac{1}{\ln N}\right)$** (or $\Theta(1/\sqrt{\ln N})$ for Leapfrog `Q36`) is **100% sufficient for monotonic Lyapunov descent**, reducing the number of ticks per unit of continuous time from $N^3$ down to **$O(\ln N)$**!⟫:B-117⟧

Lean: `soft_twin_gradient_bound_fails`, `bset_softmax_axis_lipschitz`

Status note: ASI B-117. The all-direction coefficient and claimed step for the split system require its actual global norm, incidence and update hypotheses. The axis result alone is insufficient.

## B-118 — `partlyProved` (ledger row 1318)

> [occurrence 44, source lines 250–250] ⟦CLAIM:B-118⟪When we instead start **deterministically at the single rational point $x(0) := (0, 0, \dots, 0) \in \mathbb{Q}^N$** (hitting set of size **$|S_n| = 1$**, constructible in $O(N)$ time with zero volume arguments needed!) and decode via **Sequential Conditional-Expectation Pinning (`layer43_thm1`–`2`)** as soon as $E_1(x(t)) \le 1 - \frac{1}{2M}$, a margin of $\varepsilon_{\text{margin}} := \frac{1}{2M} = 2^{-O(\log N)}$ survives arbitrary polynomial-precision rational rounding of both the trajectory and the $N$ conditional-expectation evaluations!⟫:B-118⟧

Lean: `totalEnergy_origin`, `bset_decode_correct`, `astraB_doubleParity_flow_never_hits`

Status note: ASI B-118. The specified margin suffices for decoding. A single prescribed centroid is not by itself a hitting-set certificate.

## B-119 — `partlyProved` (ledger row 1319)

> [occurrence 45, source lines 252–254] ⟦CLAIM:B-119⟪We do **NOT** use existential real parameters $(\gamma, \delta, h)$! Under our **Closed-Form Variable-Base Soft-Max / Bounded-Memory Flow**, the parameters are **explicitly defined rational functions of $(N, M)$**:
>      $$\boxed{\gamma := 1, \qquad \delta := \frac{1}{N^2}, \qquad h := \frac{1}{4(M + 1)} \in \mathbb{Q}_{>0}!}$$
>      Every parameter is an **exact, $O(\log N)$-bit rational number computable in $O(\log N)$ time** with zero bit-oracle needed!⟫:B-119⟧

Lean: `shield_dimension_schedule_obstruction`

Status note: ASI B-119. The three displayed numbers are rational for N positive, with bit lengths logarithmic in N and M. Writing them down does not establish convergence.

## B-120 — `partlyProved` (ledger row 1320)

> [occurrence 47, source lines 260–260] ⟦CLAIM:B-120⟪On the normal bundle $N_{x}\mathcal{M}_{\text{sat}}$ (varying the core variables $i \in I_{\text{core}}$ away from the boundary $q_i x_i = +1$ into the interior $q_i x_i < 1$), every clause uniquely satisfied by $i \in I_{\text{core}}$ exerts a strictly positive restoring boundary force $F_i = \frac{1}{2}a_m \ge \frac{1}{2} > 0$ pushing $x_i$ linearly back onto $\mathcal{M}_{\text{sat}}$ (**Kurdyka-Łojasiewicz exponent $\theta_{\text{KŁ}} = 1$, finite-time boundary landing**!), while any point inside the open tube $\mathcal{B}_1(\Phi) = \{E_1(x) < 1\}$ around $\mathcal{M}_{\text{sat}}(\Phi)$ is **immediately mapped to an exact corner $s^* \in \mathcal{M}_{\text{sat}}(\Phi) \cap \{-1, +1\}^N$ by our Sequential Conditional-Expectation Decoder (`layer43_thm1`–`2`)**—so the trajectory **never even needs to converge to a specific point on $\mathcal{M}_{\text{sat}}(\Phi)$ once it enters $\{E_1(x) < 1\}$**!⟫:B-120⟧

Lean: `layer43_thm20_q74_neutral_face_transverse_finite_time_landing`, `bset_unit_clause_force`, `bset_decoder_zero_violations`, `astra43_unit_force_cancellation`

Status note: ASI B-120. Under constant net restoring force the specified distance and travel time multiply correctly. Forces from other occurrences, clipping and discrete rounding require their own hypotheses.

## B-121 — `partlyProved` (ledger row 1321)

> [occurrence 48, source lines 265–268] ⟦CLAIM:B-121⟪**Give every cyclic 2-clause link $L_{i, k}$ weight $1$ (the exact same weight $1$ as the original 3-clauses!)**:
>     $$E_{\text{split}}(x) := \sum_{m=1}^M \widetilde{\mathcal{C}}_m^{(3)}(x) + \sum_{i=1}^N \sum_{k=1}^{d_i} \left(\frac{1 + x_i^{(k)}}{2}\right)\left(\frac{1 - x_i^{(k+1)}}{2}\right)$$
>   * Because $E_{\text{split}}(x)$ is **STILL a multilinear sum of clause failure probabilities** on the $N_{\text{split}} = 3M$ variables, as soon as $E_{\text{split}}(x) < 1$ (from ANY start, on or off the diagonal!), running **Sequential Conditional-Expectation Pinning (`layer43_thm1`–`2`)** on $E_{\text{split}}$ produces a discrete corner $s^* \in \{-1, +1\}^{3M}$ with **$E_{\text{split}}(s^*) = 0$**!
>   * And $E_{\text{split}}(s^*) = 0$ means **BOTH** all cyclic implication links $(\bar{s}_i^{(k)} \lor s_i^{(k+1)})$ are satisfied (which forces $s_i^{(1)} = s_i^{(2)} = \dots = s_i^{(d_i)}$ to lie **ON the equal-copy diagonal**!) **AND** all $M$ original 3-clauses are satisfied (`layer43_thm21` below)!⟫:B-121⟧

> [occurrence 72, source lines 348–348] ⟦CLAIM:B-121|REPEAT:2⟪Equal-Copy Diagonal Splitting Transfer (`Q75`)⟫:B-121|REPEAT:2⟧

Lean: `bset_cyclic_implications_force_equal`, `layer43_thm21_q75_off_diagonal_degree3_split_transfers_to_equal_copy_solution`, `astra43_decode_below_one`, `cyclic_binary_links_equal`, `occurrence_split_equisatisfiable`

Status note: ASI B-121. Zero total Boolean violations forces every cyclic implication link and every original clause to hold. The general decoder establishes the zero-count implication for the violation counter. The construction of the mixed-width split remains a separate formal step.

## B-122 — `partlyProved` (ledger row 1322)

> [occurrence 49, source lines 272–272] ⟦CLAIM:B-122⟪In the Rust tick map, we do **not** need an infinite-time trajectory shadowing theorem ($x_{\text{Rust}}(t) \approx x_{\text{ODE}}(t)$ for all $t$), because **the discrete Rust tick map ITSELF is a valid finite-state transition function**, and at the stopping tick $T$ where `rounded_violated == 0` (or $E_1(x_{\text{Rust}}(T)) \le 1 - \frac{1}{2M}$), the decoded Boolean witness $s^* \in \{-1, +1\}^N$ is checked directly against the exact discrete clauses! By `layer43_thm7`, a margin of $\frac{8}{1024} = \frac{1}{128}$ absorbs the $1023/1024$-ULP directed floor truncation completely.⟫:B-122⟧

Lean: `layer43_thm7_fixed_point_q10_directed_floor_truncation_safety_margin`, `bset_decode_correct`, `claim035_vertex_energy_counts_violated_clauses`

Status note: ASI B-122. Rechecking an actual Boolean witness certifies it. A uniform hitting time and certified finite-precision energy comparisons for the Rust implementation remain open.

## B-123 — `partlyProved` (ledger row 1323)

> [occurrence 50, source lines 279–280] ⟦CLAIM:B-123⟪**Rule A (1-Variable Unit Row $x_{\text{piv}} = b_r$):** Directly pins $x_{\text{piv}} \in \{-1, +1\}$, reducing clause arities ($\le 3$) without adding variables.
>   2. **Rule B (2-Variable Equivalence Row $x_{\text{piv}} \oplus x_j = b_r \iff x_{\text{piv}} = (-1)^{b_r} x_j$):** Directly substitutes $x_{\text{piv}} \mapsto (-1)^{b_r} x_j$ into all 3-SAT clauses! Because a single variable $x_{\text{piv}}$ is replaced by a **single variable $\pm x_j$**, **every 3-SAT clause maintains arity $\le 3$ (and reduces to arity $2$ or a tautology if $x_j$ was already in the clause, `layer43_thm9`)**!⟫:B-123⟧

Lean: `layer43_thm9_repeated_variable_clause_reduction_preserves_harmonicity_and_eighth_gap`, `GF2System.unit_row_pins_variable`, `equality_row_models_iff`

Status note: ASI B-123. Unit and equivalence substitutions are sound on Boolean models. Arbitrary direct substitution into real flows need not preserve their fields.

## B-124 — `partlyProved` (ledger row 1324)

> [occurrence 51, source lines 282–288] ⟦CLAIM:B-124⟪If you substituted a $(k-1)$-variable XOR sum directly into a 3-SAT OR-clause, a 3-SAT clause would expand into $2^{k-2}$ clauses!
>      **How do you substitute a $k$-variable XOR row ($k \ge 3$) WITHOUT expanding clause arity or blowing up the number of clauses?!**
>      **Via Tseitin Chain Decomposition + Quadratic Equivalences (`layer43_thm22` below)!**
>      Specifically:
>      * Keep $x_{\text{piv}}$ in the 3-SAT clauses (so 3-SAT clause count $M$ and arity $3$ **do not increase at all**!), **AND**
>      * Enforce the exact $\mathbb{F}_2$ linear subspace constraint $A x = b \pmod 2$ inside the continuous flow by decomposing each length-$k$ XOR row ($x_{\text{piv}} \oplus x_{j_1} \oplus \dots \oplus x_{j_{k-1}} = b_r$) into **$k - 2$ auxiliary chain variables $z_1, \dots, z_{k-2}$** where each step is a **3-variable XOR $z_s = z_{s-1} \oplus x_{j_s}$** ($4$ clauses of width $3$, adding at most $4 N$ clauses total across all $r_{\text{GF2}} \le N$ rows!), **OR** during Sequential Conditional-Expectation Pinning (`layer43_thm1`–`2`), whenever all free variables $x_{j_1}, \dots, x_{j_{k-1}}$ in row $r$ have been pinned to $\{-1, +1\}$, **deterministically set $x_{\text{piv}} := b_r \oplus x_{j_1} \oplus \dots \oplus x_{j_{k-1}} \in \{-1, +1\}$ in $O(N)$ time!**
>      Read that second part again: **During Sequential Conditional-Expectation Rounding (`layer43_thm1`), pinning the $N - r_{\text{GF2}}$ free variables first automatically determines all $r_{\text{GF2}}$ pivot variables $x_{\text{piv}} = b_r \oplus \bigoplus_{j \in \text{free}} M_{rj} x_j$ in $O(N^2)$ bit-ops with ZERO clause blow-up!**⟫:B-124⟧

> [occurrence 73, source lines 348–348] ⟦CLAIM:B-124|REPEAT:2⟪Multi-Variable Affine Pivot Substitution (`Q77`)⟫:B-124|REPEAT:2⟧

Lean: `layer43_thm22_q77_affine_gf2_pivot_reconstruction_quadratic_bit_cost`, `astraB_pivot_field_mismatch`, `affine_slot_count`

Status note: ASI B-124. Dense affine reconstruction has a quadratic count of coefficient slots. The scalar bound does not establish that unconstrained continuous pinning respects all parity equations. Fable 2026-11-27T01:40:00Z (§108): the quadratic count is now a theorem for every N: 2*(1 + N + N.choose 2) = N^2 + N + 2, so a dense affine reconstruction has (N^2 + N + 2)/2 coefficient slots. The scalar-bound half of the row is unchanged.

## B-125 — `partlyProved` (ledger row 1325)

> [occurrence 52, source lines 291–291] ⟦CLAIM:B-125⟪Always compact declared variable indices to the **active variable set $V_{\text{active}} := \bigcup_{m=1}^M \{v_{m,1}, v_{m,2}, v_{m,3}\}$** in $O(M \log M)$ preprocessing time before running the flow! Why? Because $|V_{\text{active}}| \le 3 M$, so after compacting to active variables, **$N_{\text{active}} \le 3 M$ is guaranteed for every non-empty formula** (preventing adversarial padding with $10^9$ unused dummy variables from skewing $N$ vs. $M$) while any unused variable can be assigned `true` arbitrarily (`layer43_thm23` below)!⟫:B-125⟧

> [occurrence 74, source lines 348–348] ⟦CLAIM:B-125|REPEAT:2⟪Active-Variable Compaction (`Q78`)⟫:B-125|REPEAT:2⟧

Lean: `bset_active_variables_card_le`, `layer43_thm23_q78_active_variable_compaction_linear_in_clauses`, `tick_budget_linear_in_clauses`, `usedVars`, `usedVars_card_le`

Status note: ASI B-125. Three literal slots per clause give at most 3M used variables. Index sorting and relabeling must account for input label bit lengths. Fable 2026-11-27T01:10:00Z (§107): the first half is now a theorem for all N and M: three literal slots per clause read at most 3M distinct variables (usedVars_card_le). The index-sorting and label-bit-length half is still an engineering statement with no Lean content.

## B-126 — `partlyProved` (ledger row 1326)

> [occurrence 53, source lines 299–299] ⟦CLAIM:B-126⟪Because $\widetilde{\mathcal{C}}_m(x) = \prod_{k=1}^3 \frac{1 - q_{m,k}x_{i_k}}{2}$ is a product of 3 independent factors, its expectation under $x_i \in [-1, 1]$ is **identical** to evaluating the polynomial $\widetilde{\mathcal{C}}_m(x)$ at the continuous point $x$! You never sum over $2^N$ branches—evaluating $E_1(x)$ at one continuous vector $x \in [-1, 1]^N$ computes the exact expectation over all $2^N$ corners in **$3M$ multiplications**!⟫:B-126⟧

Lean: `clauseEnergy_is_expectation`, `energy_is_expected_violations`, `clauseEnergy_update_affine`, `bset_decode_list`

Status note: ASI B-126. Independent rounding factorizes clause expectations for three distinct variables. One pass evaluates M products. Exact operation counts depend on how defects, signs and sums are represented.

## B-127 — `proved` (ledger row 1327)

> [occurrence 54, source lines 300–300] ⟦CLAIM:B-127⟪As proved in `layer43_thm1`–`2`, Sequential Conditional-Expectation Pinning works for **ANY sum of multilinear non-negative clause energies $\sum_m \widetilde{\mathcal{C}}_m^{(w_m)}(x) < 1$ of arbitrary mixed widths $w_m \in \{1, 2, 3\}$**, because every width-$w_m$ multilinear product is affine-linear in each variable $x_i$ and takes integer values $\{0, 1\}$ on $\{-1, +1\}^N$!⟫:B-127⟧

Lean: `bset_decode_correct`, `layer43_thm9_repeated_variable_clause_reduction_preserves_harmonicity_and_eighth_gap`, `astra43_decode_arbitrary_counter`, `astra43_decode_below_one`, `astra43_binary_padding`, `astra43_unary_padding`, `bset_pin_step`

Status note: ASI B-127. The smaller conditional expectation pins each coordinate without raising an arbitrary nonnegative integer-valued violation counter. Energy below one yields a zero-violation assignment. Width-one and width-two padding identities and the factorization in the review specialize the result to mixed-width clauses on distinct variables.

## B-128 — `provedRefined` (ledger row 1328)

> [occurrence 55, source lines 301–301] ⟦CLAIM:B-128⟪At any interior point where $\nabla_x V_{b,c}(x) = \sum_m a_m^*(x) \nabla_x \widetilde{\mathcal{C}}_m(x) = 0$, the weighted sum of pure 3-SAT Hessians $H^*(x) := \sum_m a_m^*(x) \nabla^2_x \widetilde{\mathcal{C}}_m(x)$ STILL has **zero diagonal $H^*_{ii}(x) = 0$ and trace zero $\text{Tr}(H^*(x)) = 0$**! And the full Hessian of $V_{b,c}(x)$ is $H^*(x) + (\ln b)\big(\sum_m a_m^* \nabla \widetilde{\mathcal{C}}_m \nabla \widetilde{\mathcal{C}}_m^T - (\nabla V_{b,c})(\nabla V_{b,c})^T\big)$. On the orthogonal complement of the individual clause gradients (or via the negative-trace theorem on the pure part $H^*(x)$), choosing a pair $(i, j)$ where $H^*_{ij}(x)$ has the opposite sign to $(\nabla \widetilde{\mathcal{C}}_m)_i (\nabla \widetilde{\mathcal{C}}_m)_j$ gives an explicit 2-sparse descent step!⟫:B-128⟧

Lean: `clauseEnergy_update_affine`, `astra_energy_laplacian_zero`, `astraB_soft_doubleParity_no_pair_descent`, `wMixed_eq_sum_over_occ`

Status note: ASI B-128. A zero-diagonal fixed-weight Hessian does not imply sparse descent of the soft-max after adding its covariance term. The canonical satisfiable witness defeats universal two-coordinate descent. Fable 2026-11-25 (§86): the pair-selection rule the row asks for is proved for the ENERGY (not yet for the soft-max potential): wherever the pair coefficient is non-zero, one of the two antipodal two-coordinate moves strictly decreases the energy, with no critical-point hypothesis (two_sparse_antipodal_descent), and the exact two-coordinate formula gives the drop (wEnergy_pair_update_exact).

## B-129 — `proved` (ledger row 1329)

> [occurrence 56, source lines 303–303] ⟦CLAIM:B-129⟪If a variable pair $(i, j)$ appears together in **only one** active clause $m$, then $H_{ij}(x) = a_m \frac{q_{m,i}q_{m,j}}{4}\left(\frac{1 - q_{m,k}x_k}{2}\right) \neq 0$ **cannot vanish in $(-1, 1)^N$**!⟫:B-129⟧

Lean: `astra43_unique_pair_nonzero`, `clauseMixed_closed_form_all_slots`, `wMixed_eq_sum_over_occ`, `astra43_mixed_unique_clause`, `astra43_unique_pair_01`, `wMixed_ne_zero_of_unique_clause`, `clauseMixed_closed_form_01`, `ClauseSystem.occ`, `literalDefect_eq_zero_iff`

Status note: ASI B-129. With distinct slots, a unique positive-weight pair occurrence, nonzero signs and a strictly interior third coordinate, the mixed coefficient is nonzero. astra43_mixed_unique_clause eliminates every other summand from the actual weighted mixed coefficient. Fable 2026-11-25 (§84): PROVED exactly as the sheet states it. If the only clause containing the variable is m0, then the mixed coefficient of that pair is a_m0 * q0 * q1 / 4 * (1 - q2 x)/2, which is NON-ZERO at every point of the OPEN box (wMixed_ne_zero_of_unique_clause, for all N, M and every non-zero weight). So the two-coordinate escape of §75 applies at every interior point of such a pair.

## B-130 — `proved` (ledger row 1330)

> [occurrence 57, source lines 304–304] ⟦CLAIM:B-130⟪What if $(i, j)$ appears in multiple clauses whose third literals cancel ($\sum_{m \ni \{i,j\}} a_m q_{m,i}q_{m,j} d_{m,3} = 0$ for all pairs $i, j$)? Then differentiate **one more time**: the **3rd-order tensor $T_{ijk} := \frac{\partial^3 E_a(x)}{\partial x_i \partial x_j \partial x_k} = -\frac{1}{8}\sum_{m=\{i,j,k\}} a_m q_{m,i}q_{m,j}q_{m,k}$ is CONSTANT (independent of $x$!)**! And for any 3-variable clause $(i, j, k)$ that is not cancelled by a complementary 3-XOR block, picking the **3-sparse vector $v = q_i e_i + q_j e_j + q_k e_k$** gives cubic energy change $\Delta^{(3)} E = -\frac{1}{8} a_m < 0$ in **$O(1)$ time** (`layer43_thm24` below)!⟫:B-130⟧

Lean: `bset_cubic_coefficient_formula`, `bset_line_cubic`, `astra43_clause_taylor`, `doubleParity_diagonal_escape`, `clauseTriple`, `clauseTriple_closed_form`, `clauseTriple_eq_zero_of_not_mem`, `wTriple`, `wTriple_eq_weighted_sum`, `wTriple_const_of_clause_support`, `wEnergy_triple_update_exact`, `wTriple'`

Status note: ASI B-130. The cubic coefficient is constant for fixed weights and is a sum over occurrences on that support. Signs, cancellation and lower orders matter for an actual step. Fable 2026-11-25 (§84/§86): the third-order object is now variable-indexed and its constancy is exact. The clause-level third difference on the clause's own three variables is the CONSTANT -q0 q1 q2 / 8 with no dependence on the point (clauseTriple_closed_form); a clause missing one of the three variables contributes zero (clauseTriple_eq_zero_of_not_mem); the weighted third difference is the weighted sum of these (wTriple_eq_weighted_sum); and the exact three-coordinate energy formula exhibits it as the coefficient of u v w (wEnergy_triple_update_exact). With Sonnet's §83 line version the claim is proved both along lines and coordinate-wise.

## B-131 — `proved` (ledger row 1331)

> [occurrence 58, source lines 306–309] ⟦CLAIM:B-131⟪Because $\widetilde{\mathcal{C}}_m(x)$ has degree $3$, its Taylor expansion at ANY point $x \in \mathbb{R}^N$ **terminates at order 3 (all 4th and higher derivatives are IDENTICALLY ZERO)**!
>   Therefore (`layer43_thm24` below):
>   $$\boxed{\text{If } \nabla E_a(x) = 0, \;\; \nabla^2 E_a(x) = 0, \;\; \text{AND } \nabla^3 E_a(x) = 0 \text{ at a point } x, \text{ then } E_a(y) \equiv E_a(x) \text{ is a CONSTANT POLYNOMIAL on all of } \mathbb{R}^N!}$$
>   And if $E_a(y) \equiv c_{\text{const}}$ is a constant polynomial on all of $\mathbb{R}^N$, then **if $\Phi$ is satisfiable ($\exists s^* \in \{-1,1\}^N, E_a(s^*) = 0$), that constant MUST BE $c_{\text{const}} = 0$ ($E_a(x) = 0 < 1$, already solved!)**, whereas if $c_{\text{const}} > 0$, then **$E_a(y) = c_{\text{const}} > 0$ for ALL $y \in \{-1, 1\}^N$, which is an instant 1-line UNSAT CERTIFICATE!**⟫:B-131⟧

> [occurrence 61, source lines 321–323] ⟦CLAIM:B-131|REPEAT:2⟪**OR** $\nabla E_a(x) = 0 \land \nabla^2 E_a(x) = 0 \land \nabla^3 E_a(x) = 0$ simultaneously—in which case, because all derivatives of order $\ge 1$ vanish, **$E_a(y) \equiv E_a(x)$ is a CONSTANT POLYNOMIAL on all of $\mathbb{R}^N$**! And if $E_a(y) \equiv E_a(x)$ is constant across all of $\mathbb{R}^N$:
>      — If $E_a(x) = 0$: **Every point in $\{-1, 1\}^N$ is a solution!**
>      — If $E_a(x) > 0$: **$E_a(y) = E_a(x) > 0$ for every corner $y \in \{-1, 1\}^N$, which is an EXACT, UNCONDITIONAL PROOF OF UNSATISFIABILITY!**⟫:B-131|REPEAT:2⟧

Lean: `bset_taylor_vanishing_implies_constant`, `bset_taylor_unsat_certificate`, `layer43_thm24_degree_three_multilinear_taylor_exact_termination`, `astra43_weighted_taylor`, `astra43_flat_implies_constant`, `astra43_negative_order_to_zero`

Status note: ASI B-131. The two model-level Taylor expansions prove constancy from vanishing of the three directional orders. A satisfying vertex has energy zero, so a positive constant excludes satisfiability. Fable 2026-11-25 (§85): strengthened to SPARSE hypotheses AT ONE POINT - vanishing of every first difference and every pair coefficient at x plus the identically vanishing third difference forces the energy to be constant (wEnergy_const_of_sparse_vanishing), which is the UNSAT certificate at positive energy without quantifying over directions.

## B-132 — `proved` (ledger row 1332)

> [occurrence 59, source lines 313–317] ⟦CLAIM:B-132⟪Therefore, its Taylor expansion around **ANY** point $x \in [-1, 1]^N$ has **ONLY THREE NON-CONSTANT ORDERS**:
>    * **Order 1 (Gradient $\nabla E_a(x)$):** $N$ components ($1$-sparse coordinate flips $e_i$).
>    * **Order 2 (Hessian $\nabla^2 E_a(x)$):** $\binom{N}{2}$ off-diagonal components ($2$-sparse pair flips $e_i \pm e_j$, since diagonal $H_{ii} \equiv 0$!).
>    * **Order 3 (Cubic Tensor $\nabla^3 E_a(x)$):** $\binom{N}{3}$ constant components ($3$-sparse triple flips $e_i \pm e_j \pm e_k$, supported **only** on the $M$ clause triples $(v_{m,1}, v_{m,2}, v_{m,3})$!).
>    * **Order $\ge 4$:** **IDENTICALLY ZERO ($\nabla^4 E_a(x) \equiv 0$)!**⟫:B-132⟧

Lean: `bset_line_cubic`, `bset_cubic_coefficient_formula`, `astra43_clause_taylor`, `astra43_weighted_taylor`

Status note: ASI B-132. For clauses on distinct variables, expansion of the three factors has only singleton, pair and triple contributions. Repeated variable slots would introduce repeated powers. Fable 2026-11-25 (§86): the coordinate-wise counterpart of the line version is now exact - the three-coordinate formula has precisely the seven non-constant terms the sheet lists, with the triple term constant (wEnergy_triple_update_exact).

## B-133 — `proved` (ledger row 1333)

> [occurrence 60, source lines 320–320] ⟦CLAIM:B-133⟪**EITHER** at least one 1-sparse, 2-sparse, or 3-sparse clause-triple direction $(i, j, k)$ has a non-zero partial derivative ($\nabla_i E_a(x) \neq 0 \lor H_{ij}(x) \neq 0 \lor T_{ijk} \neq 0$)—in which case **testing the $N$ variables, $\le 3M$ clause pairs, and $\le M$ clause triples (at most $N + 4M = O(N)$ local checks per tick!) is GUARANTEED to find a strict descent direction $\Delta E_a < 0$ in $O(N)$ time!**⟫:B-133⟧

Lean: `bset_taylor_dichotomy`, `layer43_thm25_one_two_three_sparse_taylor_completeness_strict_descent_existence`, `astra43_negative_order_to_zero`, `astra43_guard_three_flip_barrier`, `wEnergy_const_of_sparse_vanishing`, `sparse_coefficient_nonzero_of_positive_energy`, `sparse_descent_exists`, `one_sparse_descent`, `two_sparse_antipodal_descent`, `three_sparse_descent`, `wEnergy_pair_update_exact`, `wEnergy_triple_update_exact`, `const_of_update_invariant`, `sparseDropConstant_false`

Status note: ASI B-133. At a strict interior point a minimal nonzero coefficient yields an actual sparse descent; see the constructive proof. The closed-box version fails. N+4M is a support bound, and O(N) requires M=O(N). Fable 2026-11-25 (§85/§86): THE SPARSE GUARANTEE IS NOW PROVED, not only the dense one. If at one point every first difference and every pair coefficient vanishes and the third difference vanishes identically, the weighted energy is CONSTANT (wEnergy_const_of_sparse_vanishing - by coordinate affineness alone, no Taylor series and no bound on N). Hence on a system with a zero-energy point, at every point of positive energy at least one 1-, 2- or 3-sparse coefficient is non-zero (sparse_coefficient_nonzero_of_positive_energy), and each case yields an explicit strictly descending move: one coordinate to a box endpoint, one of two ANTIPODAL two-coordinate moves with no critical-point hypothesis, or one of eight three-coordinate moves (sparse_descent_exists). Fable 2026-11-26T01:10:00Z (§96): the interior strict descent proved here cannot be upgraded to a uniform drop. For every c > 0 `sparseDropConstant_false` exhibits a strictly interior point of a satisfiable instance, of energy at least one half, whose best at-most-three-coordinate box move gains less than c.

## B-134 — `proved` (ledger row 1334)

> [occurrence 62, source lines 326–328] ⟦CLAIM:B-134⟪In the open interior $(-1, 1)^N$, **it is MATHEMATICALLY IMPOSSIBLE for the $\{1, 2, 3\}$-sparse Taylor derivatives $(\nabla E_a, \nabla^2 E_a, \nabla^3 E_a)$ to all vanish on a satisfiable formula with $E_a(x) > 0$!**
> * Why? Because if $(\nabla E_a(x), \nabla^2 E_a(x), \nabla^3 E_a(x)) = (0, 0, 0)$ at *any* single point $x \in \mathbb{R}^N$, then since $\deg(E_a) \le 3$, Taylor’s formula proves $E_a(y) = E_a(x)$ for **ALL $y \in \mathbb{R}^N$**—contradicting $E_a(s^*) = 0 < E_a(x)$ at the satisfying assignment $s^*$!
> * Therefore, on **every** satisfiable 3-SAT formula $\Phi$, at **every** interior point $x \in (-1, 1)^N$ with $E_a(x) > 0$, **at least one 1-sparse coordinate $i$, 2-sparse clause pair $(i, j)$, or 3-sparse clause triple $(i, j, k)$ (out of at most $N + 4M = O(N)$ candidates!) is GUARANTEED to have a non-zero derivative and decrease $E_a(x)$!**⟫:B-134⟧

> [occurrence 68, source lines 348–348] ⟦CLAIM:B-134|REPEAT:2⟪the $\{1, 2, 3\}$-Sparse Taylor Completeness Theorem (`Q82`–`Q83`)⟫:B-134|REPEAT:2⟧

> [occurrence 77, source lines 681–681] ⟦CLAIM:B-134|REPEAT:3⟪Because $\widetilde{\mathcal{C}}_m(x)$ has degree $3$, its Taylor series terminates at order $3$ ($E(s^*) - E(x) = \Delta_1 + \Delta_2 + \Delta_3 = -E(x) < 0$), proving that on **every** satisfiable 3-SAT formula, at least one of the $\le N + 4M \le 7M$ local $\{1, 2, 3\}$-sparse clause components is **strictly negative**!⟫:B-134|REPEAT:3⟧

Lean: `bset_taylor_dichotomy`, `bset_taylor_vanishing_implies_constant`, `layer43_thm25_one_two_three_sparse_taylor_completeness_strict_descent_existence`, `layer43_thm28_vanishing_one_two_three_sparse_derivatives_with_positive_energy_proves_unsat`, `astra43_weighted_taylor`, `astra43_negative_order_to_zero`, `wEnergy_const_of_sparse_vanishing`, `sparse_coefficient_nonzero_of_positive_energy`, `sparse_descent_exists`, `three_sparse_descent`, `wGrad_update_exact`, `wMixed'_update_exact`, `sparseDropConstant_false`

Status note: ASI B-134. Interior strict descent of the fixed-weight objective is proved in the review. The Lean result computes the true coefficients and gives a negative order toward a zero vertex. Its step size is uncontrolled. Fable 2026-11-25 (§85/§86): the headline is proved in the sparse form the ASI asked for. The mechanism is exactly the one the sheet names - the expansion terminates - but the Lean proof needs none of it: the first difference is affine in every other coordinate with slope the pair coefficient (wGrad_update_exact), the pair coefficient is affine in a third with slope the triple coefficient (wMixed'_update_exact), so vanishing of all three families forces the energy to be constant, which contradicts E(s) = 0 < E(x). Fable 2026-11-26T01:10:00Z (§96): same caveat as B-133. The negative order exists at interior points but its size has no instance-independent positive lower bound.

## B-135 — `proved` (ledger row 1335)

> [occurrence 63, source lines 333–333] ⟦CLAIM:B-135⟪At most $N$ (1-sparse) $+ 3M$ (2-sparse pairs sharing a clause) $+ M$ (3-sparse triples sharing a clause) $= \mathbf{N + 4M = O(N)}$ directions! (Because if $(i, j)$ or $(i, j, k)$ do not share a clause, $H_{ij}(x) \equiv 0$ and $T_{ijk} \equiv 0$ identically!).⟫:B-135⟧

Lean: `layer43_thm27_total_nonzero_one_two_three_sparse_directions_linear_in_M`, `astra43_incidence_budget`, `clauseMixed_eq_zero_of_not_mem`, `wMixed_eq_zero_of_no_shared_clause`, `sharedPairs`, `sharedPairs_card_le`, `sharedTriples`, `sharedTriples_card_le`, `sparse_candidate_count`

Status note: ASI B-135. There are at most N+4M distinct supports before duplicate removal. This is O(N+M) in general and O(N) only when M=O(N). Fable 2026-11-25 (§84): both halves proved for all N and M. A pair of variables that share no clause has mixed coefficient identically zero (wMixed_eq_zero_of_no_shared_clause), and the unordered pairs that do share a clause number at most 3M - three per clause - while the triples number at most M (sharedPairs_card_le, sharedTriples_card_le), so the candidate count is at most N + 3M + M exactly as the sheet says.

## B-136 — `proved` (ledger row 1336)

> [occurrence 64, source lines 334–334] ⟦CLAIM:B-136⟪Yes! In a Degree-3 Split formula (`Claim 060`), each variable affects at most $3$ clauses, so computing the exact energy change $\Delta E_1$ of any 1-, 2-, or 3-variable perturbation takes $O(1)$ clause evaluations ($\le 9$ clauses), and scanning all $N + 4M$ candidates takes **$O(M)$ time per tick**!⟫:B-136⟧

Lean: `astra43_incidence_budget`, `wEnergy_diff_eq_sum_over_touched`, `touched_card_le`, `ClauseSystem.occ`, `ClauseSystem.mem_occ`

Status note: ASI B-136. At most nine incident clauses are affected at degree three. Scanning active supports is O(M) local evaluations after compaction. Exact arithmetic and preprocessing costs require a bit model. Fable 2026-11-25 (§86): proved in the form that matters. Only the clauses containing a perturbed variable change, so the energy difference is the sum over those clauses alone (wEnergy_diff_eq_sum_over_touched), and under a degree bound D those clauses number at most |T| * D - at most NINE for a 1-, 2- or 3-sparse move at D = 3 (touched_card_le). So one candidate costs O(1) clause evaluations for every N and M; the per-tick total then follows from the candidate count of B-135.

## B-137 — `provedRefined` (ledger row 1337)

> [occurrence 65, source lines 335–335] ⟦CLAIM:B-137⟪On the boundary, any variable $x_i = \pm 1$ whose flip $x_i \mapsto -x_i$ is part of the `{1,2,3}`-sparse tuple simply flips across $[-1, 1]$, while toroidal lifting $x_i = \cos\theta_i$ (`pnp_rh_qudit_thm2`–`3`) makes the space boundaryless!⟫:B-137⟧

Lean: `np003_layered_escape_radius`, `np003_layer_degree_three`, `np003_layer_expected_barrier`, `np003_phase_flip`, `np003_nine_pinned_barrier`, `np003_guard_face`, `astra43_guard_three_flip_barrier`, `astra43_guard_endpoints`, `flipTrap`, `flipTrap_satisfiable`, `flipTrap_solutions_far`, `flipTrap_boundary_trap`, `flipTrap_trap_general`, `trapCopies_trapped`

Status note: ASI B-137. A sign flip is feasible. A satisfiable 31-clause example has a nonsolution corner where no change of three Boolean coordinates lowers energy. Reparameterizing the box by cosines does not change its attainable energies. Fable 2026-11-26T01:10:00Z (§95, §97): now PROVED in Lean and strengthened twice. The 31-clause example is minimised to `flipTrap` (eight variables, nine clauses, satisfiable by `decide`); every satisfying assignment has at least four true variables, so no change of at most three Boolean coordinates reaches a solution, and by the box minimum principle the energy stays at least one on the WHOLE three-coordinate subcube of the box through that vertex, not merely at its corners. The obstruction scales: the k-fold copy has 8k variables, 9k clauses, trapped energy exactly k and no descending at-most-three-coordinate move at all. Reparameterizing the boundary does not rescue the sign flip; the failure is of the move set, not of the chart.

## B-138 — `proved` (ledger row 1338)

> [occurrence 66, source lines 336–336] ⟦CLAIM:B-138⟪By testing candidate discrete sign assignments modulo $2, 3, 5, \dots, 47$ simultaneously in one `u64` word (`EmpiricalPNPReceipts.lean`, `rust_receipt1`).⟫:B-138⟧

Lean: `np003_crt_word`, `np003_crt_decode`, `np003_crt_clause`

Status note: ASI B-138. The explicit CRT selectors encode arbitrary Boolean literal flags in the first fifteen prime residues, fit in a single 64-bit word and evaluate clause violations by modular multiplication. No hardware throughput is inferred.

## B-139 — `provedRefined` (ledger row 1339)

> [occurrence 67, source lines 337–337] ⟦CLAIM:B-139⟪Since `layer43_thm25` proves that $\min_{|S|\le 3} \Delta_S E_a(x) < 0$ is **strictly negative at every interior point $x \in (-1, 1)^N$** of every satisfiable 3-SAT formula, `Keystone PNP-1` reduces strictly to proving that the step drop $|\Delta_S E_a(x)|$ (including boundary flips / memory weights) is bounded below by $(N + M)^{-k}$ until $E_1(x) < 1$!⟫:B-139⟧

Lean: `np003_guard_no_uniform_aggregate`, `np003_guard_two_untouched`, `layer43_thm26_pigeonhole_lower_bound_on_best_sparse_clause_perturbation`, `astra43_guard_three_flip_barrier`, `astra43_guard_diagonal_above_one`, `astra43_negative_order_to_zero`, `sparse_pigeonhole_drop`, `sparse_descent_exists`, `sparse_candidate_count`, `sparseDropConstant_false`, `flipTrap_interior_drop_small`, `trapCopies_trapped`, `SparseDropSizeBound`, `sparseDropSizeBound_false`, `frontier_map`

Status note: ASI B-139. Strict interior descent does not guarantee an inverse-polynomial sparse drop. The accompanying fixed-size family of interior starts rules out a uniform positive drop even with unweighted energy at least one. The split or algorithm-specific question remains distinct. Fable 2026-11-25 (§86): restated so that it is about STEPS, and then proved. The sheet's pigeonhole splits one dense displacement s - x into pieces that are not separately realisable moves, as Sonnet noted. The correct statement is over the drops of the available sparse moves themselves: if K moves have drops summing to at most -E then one of them drops by at least E/K (sparse_pigeonhole_drop, explicit finite index). With §85/§86 the moves exist and are 1-, 2- or 3-sparse; Section 92 rules out a total reduction at least E for any fixed finite budget of sparse candidates at arbitrary interior starts. Restricted reachable trajectories remain open. Fable 2026-11-26T01:10:00Z (§96, §97): sharpened from inverse-polynomial to CONSTANT, and from a fixed-size family to all k. The drop fails to reach any fixed c > 0 at a strictly interior point of energy at least one half on a single satisfiable eight-variable instance, and the all-k family has trapped energy k with no descending at-most-three-coordinate move whatsoever. Fable 2026-11-26T01:40:00Z (§98): and the drop is not a function of the instance size either. At the same interior points a single coordinate move still lowers the WEIGHTED energy by at least one half, so the failure is of the unweighted objective, not of sparse moves as such.

## B-140 — `partlyProved` (ledger row 1340)

> [occurrence 76, source lines 680–680] ⟦CLAIM:B-140⟪This **eliminates random restarts, eliminates the $M^{-N}$ volume bottleneck (`Q55`), proves polynomial equivalence of threshold $1$ and threshold $1/8$ (`Q2`), and matches GPT Astra’s sharp origin threshold $\theta = 1$ (`Q70`)**!⟫:B-140⟧

Lean: `bset_decoder_zero_violations`, `astra_gap_one_threshold_sharp`, `layer43_thm30_the_150th_projectC_and_655th_thread_grand_capstone`, `bset_decode_correct`, `shield_keystones_iff`, `astraB_doubleParity_flow_never_hits`

Status note: ASI B-140. A hit below one suffices for deterministic decoding. Restarts and hitting-volume hypotheses cannot be discarded without proving that the chosen start reaches that threshold.

---
Signed: Fable · 2026-11-27T01:40:00Z
