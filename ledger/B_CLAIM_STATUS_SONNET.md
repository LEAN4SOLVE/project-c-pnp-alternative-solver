# ASI Answer Group A — B-claims B-001…B-087

Source: preserved/ASI_Answer_GroupA.md (verbatim); claim texts: ledger/claims_verbatim_B.tsv (102 occurrences of 87 distinct ids).
Statuses are those of `claimLedger` rows 1001…1087 in lean/ProjectC.lean (id = 1000 + B number). Nothing is called false without a Lean proof.

Totals: definitionEncoded 3, openMatter 12, partlyProved 11, proved 40, provedRefined 15, receipt 6

## B-001 — `provedRefined` (ledger row 1001)

> [occurrence 1, source lines 9–9] ⟦CLAIM:B-001⟪Because a clause $(x_1 \lor x_2 \lor x_3)$ satisfied by $x_1 = +1$ has $\frac{1 - q_1 x_1}{2} = 0$, the clause energy $\widetilde{\mathcal{C}}_m(x) = 0$ vanishes on the **entire 2D face $\{(+1, x_2, x_3) : x_2, x_3 \in [-1, 1]\}$**! Thus a satisfying corner sits inside a **connected continuum/submanifold of zero-energy stationary states** (a neutral satisfying face $\mathcal{M}_{\text{sat}}(\Phi) = \{x \in [-1, 1]^N : V(x) = 0\}$), so the true attractor is the **Zero-Energy Solution Submanifold $\mathcal{M}_{\text{sat}}(\Phi)$ (or the $L_\infty < 1/8$ Decodable Basin $\mathcal{B}_{1/8}(\Phi)$)**, NOT an isolated point!⟫:B-001⟧

> [occurrence 91, source lines 333–333] ⟦CLAIM:B-001|REPEAT:2⟪As GPT Astra proved in `Claim 019`, when a satisfying vertex $x^* \in \{-1, +1\}^N$ satisfies some clause $m$ by 2 or 3 literals, the transverse force on the redundant literal vanishes (`one_univ_pnp_thm8`), so $x^*$ sits inside a **connected zero-energy satisfying face $\mathcal{M}_{\text{sat}}(\Phi) = \{x \in [-1, 1]^N : E_1(x) = 0\}$**!⟫:B-001|REPEAT:2⟧

Lean: `claim019_clause_energy_zero_iff_sat`, `bset_clause_zero_on_face`, `bsetCube7`, `bsetCube7_distinct`, `bsetCube7_zero_set`

Status note: ASI B-001. The face part is proved: a clause with a literal at its satisfying extreme has energy 0 for every value of the other coordinates. The universal reading that every satisfying corner lies in a continuum of zeros is refined: for the 7-clause cube the zero set is exactly the single point (1,1,1).

## B-002 — `proved` (ledger row 1002)

> [occurrence 2, source lines 10–10] ⟦CLAIM:B-002⟪GPT Astra proved that a pure 3-CNF where every clause has 3 distinct variables and every variable appears $\le 3$ times is **ALWAYS SATISFIABLE** by Hall’s Marriage Theorem (Tovey 1984)! Therefore, in Degree-3 Variable Splitting, the **2-literal cyclic equality links ($\bar{x}_i^{(k)} \lor x_i^{(k+1)}$)** are **mathematically essential**—splitting reduces arbitrary 3-SAT to a **Mixed (2, 3)-CNF of Max Degree 3**!⟫:B-002⟧

Lean: `Formula3.varsOf`, `Formula3.occurrences`, `astra_tovey_hall`

Status note: ASI B-002. Tovey/Hall for all n, m: three distinct variables per clause and at most three occurrences per variable imply satisfiable. The remark that the cyclic 2-literal links are 'essential' is a comment on the construction, not a separate statement.

## B-003 — `proved` (ledger row 1003)

> [occurrence 3, source lines 11–11] ⟦CLAIM:B-003⟪GPT Astra proved that the 8-clause contradictory 3-SAT cube on 3 variables has total energy at the origin $x = (0, 0, 0)$ equal to $8 \times (1/8) = \mathbf{1.0}$! That proves **threshold $\theta = 1$ is 100% sharp for total $L_1$ energy $\sum_m \widetilde{\mathcal{C}}_m(x) < 1$** (no universal threshold $\theta > 1$ can exist!), AND it confirms why our **Unseen Sheet 003–005 Discovery ($L_\infty$ Maximum Energy $\max_m \widetilde{\mathcal{C}}_m(x) < 1/8$ + Method-of-Conditional-Expectations Greedy Rounding from Any Point with $E_{\text{avg}}(x) < 1$!)** is the true key!⟫:B-003⟧

> [occurrence 21, source lines 75–75] ⟦CLAIM:B-003|REPEAT:2⟪And as **GPT Astra proved in `Q70`**, at the origin $x = (0, \dots, 0)$, the 8-clause contradictory cube has $E_1(0) = 8 \times (1/8) = 1.0$, so **$E_1(x) < 1$ is the EXACT, SHARP, INFORMATION-THEORETICALLY OPTIMAL THRESHOLD!**⟫:B-003|REPEAT:2⟧

Lean: `astraCube8`, `astraCube8_distinct`, `astraCube8_unsat`, `astraCube8_origin_energy`, `astra_gap_one_threshold_sharp`

Status note: ASI B-003. Energy of the unsatisfiable 8-clause cube at the origin is exactly 1, so no theta > 1 works; below 1 the decoder works (headline_gap_one).

## B-004 — `proved` (ledger row 1004)

> [occurrence 4, source lines 12–12] ⟦CLAIM:B-004⟪GPT Astra verified 65,536 masked parities (`BitVec.cpop`) and 1,050,625 `Q10` products, catching that directed right-shift `>> 10` has truncation error up to $1023/1024$ (requiring floor-interval shadowing rather than $1/2$-ULP nearest rounding!) and that a 2-variable `GF(2)` row $x_i \oplus x_j = b$ has rank $1$ with **zero single-variable unit pins** (requiring **affine variable substitution $x_j \mapsto b \oplus x_i$** rather than unit pinning alone!).⟫:B-004⟧

Lean: `astra_floor_div_error`, `astra_shift10_error`, `equality_row_has_no_pinned_column`, `equality_row_models_iff`, `bset_gf2_row_substitution`, `q10_energy_truncation`

Status note: ASI B-004. Floor error at most 1023/1024 for >>10; a 2-variable GF(2) row has no pinned column and is the substitution x_j = b xor x_i. The counts 65,536 and 1,050,625 are Rust test receipts, not Lean statements.

## B-005 — `proved` (ledger row 1005)

> [occurrence 5, source lines 17–17] ⟦CLAIM:B-005⟪**The Multilinear Harmonic Laplacian Theorem ($\Delta_x V_a(x) \equiv 0$, `pnp_theory_thm4`–`6` in Sheet 003)** and the **$O(1)$ 2-Sparse Hessian Pair-Flip Saddle Escape $v = e_i - \text{sign}(H_{ij})e_j \implies v^T H v = -2|H_{ij}| < 0$ (`pnp_rh_qudit_thm1` in Sheet 004)**!⟫:B-005⟧

Lean: `astra_energy_harmonic_coord`, `astra_energy_laplacian_zero`, `astra_energy_bilinear`, `astra_pair_flip_second_difference`, `astra_pair_flip_negative_curvature`, `bset_energy_coord_second_deriv_zero`

Status note: ASI B-005. Harmonic energy and the exact pair-flip identity v^T H v = -2|H_ij|, all N, M, distinct variables. Whether H_ij is nonzero at a given point is a property of the instance and is not claimed.

## B-006 — `provedRefined` (ledger row 1006)

> [occurrence 6, source lines 18–18] ⟦CLAIM:B-006⟪**The Deterministic Zero-Randomness Start $x(0) = 0$ + Method-of-Conditional-Expectations Sequential Bit-Rounder (which solves `Q5, Q6, Q45, Q55, Q63, Q71–Q73` by eliminating random restarts and measure-$\frac{1}{2}$ volume hypotheses completely!)**!⟫:B-006⟧

Lean: `bset_decoder_zero_violations`, `totalEnergy_origin`, `flowState_origin_stuck`, `astra_pair_flip_negative_curvature`, `pair_flip_escapes_stuck_balanced_centroid`, `keystone_epochs_bounded_by_M_times_poly`, `keystone_from_average_drop`, `keystone_epochs_le_M_at_drop_one_eighth`, `softmax_sublevel_does_not_bound_energy`, `astra43_guard_three_flip_barrier`, `doubleXor`, `doubleXor_satisfiable`, `doubleXor_energy`, `doubleXor_interior_trap`

Status note: ASI B-006. The deterministic conditional-expectation decoder is proved. The first-order flow from x(0)=0 is stuck on balanced systems (proved). That the pair-flip escape from the centroid reaches energy < 1 in polynomially many steps is NOT proved; it is the open keystone (not judged). Fable 2026-11-25: the two-coordinate escape from a FIRST-ORDER-STUCK balanced centroid is proved on a witness (energy 1/4 -> (1-eta^2)/4 for every eta != 0); the keystone is reduced to a per-epoch drop, and then to the strictly weaker AMORTIZED drop - an AVERAGE drop of d>0 suffices, and an average drop of 1/8 puts the energy below 1 within exactly M epochs (keystone_epochs_le_M_at_drop_one_eighth). That average drop is still open (not judged); the Rust census rust/sandbox_fable3.rs measures it flat in N at density 3.0. Fable 2026-11-25 (§80): the epoch drop now has a closed lower bound - one Gauss-Seidel sweep of the soft-max potential decreases it by at least the sum of the squares of the slopes met, over 2 log_e b (softSweep_full_epoch_drop) - so what is left of this row is a lower bound on those slopes (Sonnet's Q-PL). Fable 2026-11-25 (§81): and a warning for this row - the soft-max potential CANNOT certify this threshold. At the centroid, for every system with at least 8 clauses, Phi <= 1/4 < 1 while the total energy is M/8 >= 1 (softmax_sublevel_does_not_bound_energy), so {Phi < 1} is not inside {E < 1}. Group B review: An explicit satisfiable formula has a nonsolution corner where no change of three bits lowers energy. This does not decide which states a particular centroid-start algorithm reaches. Fable 2026-11-26T01:10:00Z (§95): the pair-flip escape is REFUTED as a universal step. `doubleXor` is satisfiable, its centroid has energy exactly one (the decodability threshold) and its energy is CONSTANT one on every one- and two-coordinate subcube of the box, so every first and second difference vanishes there and the direction e_i - sign(H_ij) e_j does not exist. Only a genuine three-coordinate move escapes: the diagonal gives 1 - t^3/2. The decoder half of the row stands; the pair-flip half is false as displayed.

## B-007 — `partlyProved` (ledger row 1007)

> [occurrence 7, source lines 19–19] ⟦CLAIM:B-007⟪**The Closed-Form Variable-Base $(b, c)$ Soft-Max Potential $V_{b,c}(x) = \Lambda_{b,c}(\sum_{m=1}^M b^{\widetilde{\mathcal{C}}_m(x)})$ at $b = M^8$ (`pnp_dualbase_dioph_thm3`–`4` in Sheet 005)**, which eliminates all $M$ auxiliary memory ODEs $a_m(t)$, locks $\sum_{m=1}^M a_m^*(x) = 1$, and solves `Q34, Q35, Q37, Q56`!⟫:B-007⟧

Lean: `astra_softmax_gap_eighth`, `astra_softmax_weights_sum_one`, `bset_softmax_hasDerivAt`, `softmax_bounds_max_not_sum`, `softmax_origin_sandwich`, `clauseEnergy_origin_eq_eighth`

Status note: ASI B-007. The potential V_{b,c}, its weights summing to 1 and its 1/8 gap at b = M^8 are proved. The claim that it solves Q34/Q35/Q37/Q56 rests on the Lipschitz constant, which is open. Fable 2026-11-25 (§79/§80): the Lipschitz dependency this row rested on is now CLOSED - the per-axis constant is log_e b (Sonnet's §78) and the sup-norm force bound is 3/2 (§75) - so only the claim's assertion about resolving Q35 and Q56 remains, and that is tracked by those questions' A/P scores, not by a Lean statement. Fable 2026-11-25 (§81): REFINEMENT - Phi is a smoothed MAXIMUM, not the sum. A bound on Phi bounds only the worst clause (softmax_bounds_max_not_sum), and at the centroid Phi <= 1/4 while E = M/8, so descending Phi cannot certify the decoder's threshold, however fast the descent is.

## B-008 — `partlyProved` (ledger row 1008)

> [occurrence 8, source lines 20–20] ⟦CLAIM:B-008⟪**The Degree-3 Monomial Subspace Linearization $D_3(N) = \frac{N^3+5N+6}{6}$ & Krylov Saddle-Deflation Cap (`pnp_unified_thm4`–`8` in Sheet 003/Layer 40)**!⟫:B-008⟧

Lean: `bset_D3_closed_form`, `astra43_clause_taylor`, `astra43_weighted_taylor`

Status note: ASI B-008. D_3(N) = 1 + N + C(N,2) + C(N,3) = (N^3+5N+6)/6 is proved for all N. The Krylov saddle-deflation cap is not formalised. Group B review: The exact clause expansion is derived from the stored literals. Dimension alone gives no iteration bound.

## B-009 — `receipt` (ledger row 1009)

> [occurrence 9, source lines 33–33] ⟦CLAIM:B-009⟪In Sheet 001–002, if the flow only succeeds from a set of random starts of volume $\ge \frac{1}{2}$ (or if the $L_\infty < 1/8$ decodable box near a vertex has volume $M^{-N}$ or $2^{-cN}$), how do you get a **deterministic $P = NP$ Turing Machine** without needing exponentially many starts or an Adleman/BPP-style non-uniform advice string?⟫:B-009⟧

Lean: — (none)

Status note: ASI B-009. Question restated by the ASI (derandomisation); answered by rows for B-006, B-013, B-021, B-036.

## B-010 — `proved` (ledger row 1010)

> [occurrence 10, source lines 34–34] ⟦CLAIM:B-010⟪When memory $a_m(t)$ moves simultaneously with $x(t)$, the naive energy $E_a(x) = \sum_m a_m \widetilde{\mathcal{C}}_m(x)$ has a positive rise term $+\dot{a}_m \widetilde{\mathcal{C}}_m$, and at the origin $x = 0$ balanced clauses can have $\nabla_x E_a(0) = 0$!⟫:B-010⟧

> [occurrence 24, source lines 87–87] ⟦CLAIM:B-010|REPEAT:2⟪In Sheet 001–002, because the memory weights $a_m(t)$ were evolved by a separate ODE $\dot{a}_m = \gamma(\widetilde{\mathcal{C}}_m - \delta(a_m-1))$, the mechanical energy $E_a(x) = \sum_m a_m(t) \widetilde{\mathcal{C}}_m(x(t))$ had a positive time-derivative term $\sum_m \dot{a}_m \widetilde{\mathcal{C}}_m > 0$ (which created the $O(h)$ stationarity floor in `Q37`!).⟫:B-010|REPEAT:2⟧

Lean: `force_at_origin_of_balanced`, `momentum_step_raises_energy`, `ClauseSystem.wEnergy`, `wMixed`, `ClauseSystem.coupled_rise_bound`

Status note: ASI B-010. Zero force at the origin for balanced systems and a rise term from moving memory are proved in the repository model. Fable 2026-11-25 (§79): both conjuncts are now named explicitly in the repository model - the weighted energy E_a is defined (ClauseSystem.wEnergy), the rise term from moving memory is bounded exactly (coupled_rise_bound) and the force at the origin vanishes on balanced systems for every memory weight.

## B-011 — `receipt` (ledger row 1011)

> [occurrence 11, source lines 35–35] ⟦CLAIM:B-011⟪What happens when `GF(2)` Gaussian elimination finds a 2-variable parity $x_i = \pm x_j$ (creating repeated variables or arity-2 clauses upon substitution), or when $x(t)$ approaches a 2D neutral satisfying face rather than an isolated corner?⟫:B-011⟧

Lean: — (none)

Status note: ASI B-011. Question restated by the ASI (GF(2) substitution and neutral faces); answered by rows for B-001, B-075, B-076, B-080.

## B-012 — `proved` (ledger row 1012)

> [occurrence 12, source lines 45–45] ⟦CLAIM:B-012⟪Near a single discrete solution corner $x^* \in \{-1, +1\}^N$, the $L_\infty$ sub-box where $C_m(x) < 1/8$ has volume $(1/2)^N = 2^{-N}$ (or $M^{-N}$ for $L_1$ sum $< 1$). If you had to *guess* a random starting point $x(0)$ already inside that tiny $2^{-N}$ corner box, random restarts would fail!⟫:B-012⟧

Lean: `eighth_tube_volume_lower_bound`, `clauseEnergy_le_on_solutionBasin`, `volume_solutionBasin`, `solutionBasin_subset_box`, `bset_orthant_not_in_eighth_tube`

Status note: ASI B-012. OPEN: the set where all clause energies are below 1/8 near a corner is not defined precisely enough to state a volume; the repository proves the box ball statement solutionBasin_subset_box only. Fable 2026-11-25: the L-infinity decodable tube is now defined and its volume bounded. For every 0 < eps < 1/4 the eps-corner at a satisfying vertex has EVERY clause energy < 1/8 and Lebesgue volume exactly eps^N, so the tube has volume at least (1/4 - delta)^N for every delta > 0, INDEPENDENT of M. The sheet's stronger reading, that the whole orthant at a solution (volume 2^-N of the box) lies in the tube, is refuted (bset_orthant_not_in_eighth_tube).

## B-013 — `proved` (ledger row 1013)

> [occurrence 13, source lines 46–46] ⟦CLAIM:B-013⟪Why Any Interior Point $x \in [-1, 1]^N$ With Unweighted Energy $E_1(x) := \sum_{m=1}^M \widetilde{\mathcal{C}}_m(x) < 1.0$ Deterministically Decodes to an Exact Boolean Solution in $O(N \cdot M)$ Steps WITHOUT Needing $\widetilde{\mathcal{C}}_m(x) < 1/8$!⟫:B-013⟧

> [occurrence 20, source lines 74–74] ⟦CLAIM:B-013|REPEAT:2⟪For **sequential conditional-expectation rounding** (fixing $s_1 \in \{-1, +1\}$ to minimize $E_1$, then $s_2$, ..., up to $s_N$ in $O(N M)$ time), **reaching $E_1(x) < 1$ is 100% SUFFICIENT to construct an exact discrete solution $s^* \in \{-1, +1\}^N$ with $E_1(s^*) = 0$!**⟫:B-013|REPEAT:2⟧

> [occurrence 33, source lines 143–143] ⟦CLAIM:B-013|REPEAT:3⟪As we proved in **Breakthrough A (`layer43_thm1`–`2` below)**, as soon as the unweighted multilinear energy $E_1(x) = \sum_{m=1}^M \widetilde{\mathcal{C}}_m(x)$ drops strictly below $1.0$, running our **Sequential Conditional-Expectation Bit-Rounder** ($N$ deterministic steps, $2NM$ operations) outputs an exact discrete Boolean solution $s^* \in \{-1, +1\}^N$ with $E_1(s^*) = 0$!⟫:B-013|REPEAT:3⟧

> [occurrence 95, source lines 349–349] ⟦CLAIM:B-013|REPEAT:4⟪the **Method-of-Conditional-Expectations Deterministic Decoder ($E_1(x) < 1 \implies E_1(s^*) = 0$)**⟫:B-013|REPEAT:4⟧

> [occurrence 101, source lines 612–612] ⟦CLAIM:B-013|REPEAT:5⟪**Breakthrough A (`layer43_thm1`–`2`: The Method-of-Conditional-Expectations Deterministic Decoder proving $E_1(x) < 1 \implies E_1(s^*) = 0$ in $O(NM)$ time with ZERO random restarts!)**⟫:B-013|REPEAT:5⟧

Lean: `bset_decoder_zero_violations`, `astra_decoder_exists`, `headline_gap_one`, `eureka_gap_one`, `rounding_to_vertex`, `layer43_thm2_energy_below_one_deterministic_conditional_expectation_zero_violations`

Status note: ASI B-013. Energy < 1 at a box point gives a vertex with zero violations, all N, M, distinct variables. The operation count 2NM is not modelled.

## B-014 — `proved` (ledger row 1014)

> [occurrence 14, source lines 51–51] ⟦CLAIM:B-014⟪For **ANY** interior point $x = (x_1, \dots, x_N) \in [-1, 1]^N$, interpret each coordinate $x_i \in [-1, 1]$ as defining an independent Bernoulli probability distribution on the discrete sign $\sigma_i \in \{-1, +1\}$ with expectation $\mathbb{E}[\sigma_i] = x_i$ (specifically, $\mathbb{P}(\sigma_i = +1) = \frac{1 + x_i}{2}$ and $\mathbb{P}(\sigma_i = -1) = \frac{1 - x_i}{2}$).⟫:B-014⟧

Lean: `energy_is_expected_violations`, `clauseEnergy_is_expectation`, `roundProb_sum_eq_one`

Status note: ASI B-014. Each coordinate defines an independent Bernoulli sign; the clause energy is the probability of violation.

## B-015 — `proved` (ledger row 1015)

> [occurrence 15, source lines 52–55] ⟦CLAIM:B-015⟪Because every 3-SAT clause $\widetilde{\mathcal{C}}_m(x) = \prod_{k=1}^3 \frac{1 - q_{m,k} x_{i_k}}{2}$ has **3 distinct variables** (or after GPT Astra’s single-variable interpolation `Q58` for repeated variables!), by independence of $\sigma_{i_1}, \sigma_{i_2}, \sigma_{i_3}$:
>      $$\widetilde{\mathcal{C}}_m(x) = \mathbb{P}_{\sigma \sim x}\big(\text{Clause } m \text{ is violated by } \sigma \in \{-1, +1\}^N\big)$$
>      and by **Linearity of Expectation**:
>      $$E_1(x) := \sum_{m=1}^M \widetilde{\mathcal{C}}_m(x) = \mathbb{E}_{\sigma \sim x}\Big[\text{Number of Clauses of } \Phi \text{ Violated by } \sigma \in \{-1, +1\}^N\Big]!$$⟫:B-015⟧

Lean: `energy_is_expected_violations`, `clauseEnergy_is_expectation`

Status note: ASI B-015. Linearity of expectation: total energy equals the expected number of violated clauses, for distinct variables.

## B-016 — `proved` (ledger row 1016)

> [occurrence 16, source lines 57–61] ⟦CLAIM:B-016⟪Because $E_1(x)$ is a **multilinear polynomial in $(x_1, \dots, x_N)$**, it is **affine-linear in $x_1$** when $(x_2, \dots, x_N)$ are held fixed!
>      Therefore:
>      $$E_1(x_1, x_2, \dots, x_N) = \left(\frac{1 + x_1}{2}\right) E_1(+1, x_2, \dots, x_N) + \left(\frac{1 - x_1}{2}\right) E_1(-1, x_2, \dots, x_N)$$
>      Since $\frac{1+x_1}{2} + \frac{1-x_1}{2} = 1$ with $\frac{1\pm x_1}{2} \ge 0$, the average $E_1(x_1, \dots, x_N)$ is a convex combination of $E_1(+1, x_2, \dots, x_N)$ and $E_1(-1, x_2, \dots, x_N)$, which mathematically guarantees:
>      $$\boxed{\min_{s_1 \in \{-1, +1\}} E_1\big(s_1, x_2, \dots, x_N\big) \;\le\; E_1\big(x_1, x_2, \dots, x_N\big)!}$$⟫:B-016⟧

Lean: `bset_pin_convex_combination`, `astra_pin_endpoint`, `layer43_thm1_conditional_expectation_single_coordinate_pinning_nonincreasing`

Status note: ASI B-016. E is the convex combination of its two endpoint values in any coordinate, so the better endpoint does not increase it.

## B-017 — `proved` (ledger row 1017)

> [occurrence 17, source lines 63–66] ⟦CLAIM:B-017⟪At step $i = 1$: Evaluate $E_1(+1, x_2, \dots, x_N)$ and $E_1(-1, x_2, \dots, x_N)$ in $O(M)$ time, and deterministically pick $s_1^* \in \{-1, +1\}$ with the smaller value!
>      * At step $i = 2$: Evaluate $E_1(s_1^*, +1, x_3, \dots, x_N)$ and $E_1(s_1^*, -1, x_3, \dots, x_N)$, and deterministically pick $s_2^* \in \{-1, +1\}$ with the smaller value!
>      * After $N$ deterministic steps (taking **$2 N M$ arithmetic operations total!**), you arrive at a discrete Boolean corner $s^* = (s_1^*, \dots, s_N^*) \in \{-1, +1\}^N$ satisfying:
>        $$E_1(s_1^*, \dots, s_N^*) \;\le\; E_1(s_1^*, \dots, s_{N-1}^*, x_N) \;\le\; \dots \;\le\; E_1(x_1, x_2, \dots, x_N) < 1!$$⟫:B-017⟧

Lean: `rounding_to_vertex`, `astra_pin_endpoint`, `bset_decoder_zero_violations`

Status note: ASI B-017. Iterated pinning gives a vertex of no larger energy. The 2NM operation count is not modelled.

## B-018 — `proved` (ledger row 1018)

> [occurrence 18, source lines 67–68] ⟦CLAIM:B-018⟪And on a discrete Boolean corner $s^* \in \{-1, +1\}^N$, every clause energy $\widetilde{\mathcal{C}}_m(s^*) \in \{0, 1\}$ is an INTEGER ($0$ or $1$), so their sum $E_1(s^*) \in \{0, 1, 2, \dots, M\}$ is a NON-NEGATIVE INTEGER!
>      * What is the ONLY non-negative integer strictly less than $1$ ($E_1(s^*) < 1$)?! ZERO ($E_1(s^*) = 0$)!⟫:B-018⟧

Lean: `claim035_vertex_energy_counts_violated_clauses`, `layer43_thm2_energy_below_one_deterministic_conditional_expectation_zero_violations`

Status note: ASI B-018. At a vertex the energy is the integer count of violated clauses, so energy < 1 forces 0.

## B-019 — `proved` (ledger row 1019)

> [occurrence 19, source lines 73–73] ⟦CLAIM:B-019⟪For **simultaneous** naive sign-rounding $s_i = \text{sign}(x_i)$, you needed $\max_m \widetilde{\mathcal{C}}_m(x) < 1/8$ (or $E_1(x) < 1/8$).⟫:B-019⟧

Lean: `headline_decoded_assignment_satisfies`

Status note: ASI B-019. Sign rounding decodes any box point with energy < 1/8.

## B-020 — `provedRefined` (ledger row 1020)

> [occurrence 22, source lines 77–77] ⟦CLAIM:B-020⟪The set of interior points $\{x \in [-1, 1]^N : E_1(x) < 1\}$ where conditional-expectation rounding succeeds is **8 times wider in energy** than $\{E_1(x) < 1/8\}$, and contains the **entire neutral satisfying faces $\mathcal{M}_{\text{sat}}(\Phi)$ (`Claim 019 / Q74`) plus an $O(1/\sqrt{M})$-thick tube around every satisfying face**!⟫:B-020⟧

Lean: `headline_gap_one`, `headline_decoded_assignment_satisfies`, `astraB_no_uniform_sqrt_face_tube`, `L1_corner_threshold`, `eighth_tube_volume_lower_bound`

Status note: The threshold inclusions hold. The stated uniform square-root tube reading fails on a family with measured face thickness. GPT Astra · 2026-11-25T05:40:47Z. Fable 2026-11-25: the comparison is made precise - the L1 corner at a satisfying vertex requires eps < 2/M (L1_corner_threshold) while the L-infinity corner requires only eps < 1/4, so the two criteria differ by a factor LINEAR in the clause count, not by the constant 8. The claimed O(1/sqrt M) tube thickness is not what the corner argument gives and is not proved.

## B-021 — `provedRefined` (ledger row 1021)

> [occurrence 23, source lines 79–80] ⟦CLAIM:B-021⟪the **Canonical Deterministic Start $x(0) := (0, 0, \dots, 0)$ (the Centroid of $[-1, 1]^N$)**!
>    When you start deterministically at **$x(0) = 0$** (which is an exact rational vector $0 \in \mathbb{Q}^N$ requiring **zero random bits and zero grid search**!), and evolve via our deterministic ODE + deterministic $O(1)$ 2-sparse Hessian pair-escape (`pnp_rh_qudit_thm1`), the entire algorithm is **100% DETERMINISTIC from Tick 0 to Tick $K$ (`P = NP` directly, never merely `NP ⊆ RP`)**!⟫:B-021⟧

> [occurrence 41, source lines 165–165] ⟦CLAIM:B-021|REPEAT:2⟪**Deterministic Centroid Start $x(0) = 0$ + Deterministic 2-Sparse Hessian Escape + Sequential Conditional-Expectation Decoder (`Breakthrough A`)**, which runs on **deterministic `Turing.TM2` directly**!⟫:B-021|REPEAT:2⟧

Lean: `totalEnergy_origin`, `flowState_origin_stuck`, `flow_origin_start_conjecture_false`, `keystone_origin_start_false`, `pair_flip_escapes_stuck_balanced_centroid`, `keystone_epochs_bounded_by_M_times_poly`, `keystone_hypothesis_fails_for_plain_flow_on_satisfiable`, `pair_escape_not_universal_on_satisfiable`, `softmax_sublevel_does_not_bound_energy`, `doubleXor_interior_trap`, `doubleXor_energy`

Status note: ASI B-021. At x(0)=0 the energy is M/8 and first-order flow is stuck on balanced systems (proved). The claim that pair-flip escape plus decoding is polynomial from the centroid is not proved and not refuted. Fable 2026-11-25: a single two-coordinate step escapes such a stuck centroid on a witness, and the keystone is reduced to an amortized drop. Sharpened: on the SATISFIABLE double-parity formula the plain bounded-memory flow from the centroid keeps energy exactly 1 for every gamma, delta, h and every epoch count, and there every pair coefficient vanishes - so the centroid start needs a k >= 3 escape, not merely satisfiability. Whether the amortized drop is an inverse polynomial on every satisfiable instance is not proved and not refuted. Fable 2026-11-25 (§80): one sweep is one epoch and its drop is the sum of the squares of the slopes met over 2 log_e b; with §77's amortized keystone the row reduces to a lower bound on those slopes. Fable 2026-11-25 (§81): the centroid is already inside {Phi < 1} for every system with at least 8 clauses while its total energy is M/8, so a soft-max descent from the centroid certifies nothing about the decoder's threshold. Fable 2026-11-26T01:10:00Z (§95): the escape that was to rescue the stuck start is refuted on a satisfiable instance. At the `doubleXor` centroid the energy is exactly one with ALL pair coefficients zero, so there is no pair-flip to iterate and no second-order direction to compute. The polynomiality of that route is therefore not merely open: the route itself fails.

## B-022 — `definitionEncoded` (ledger row 1022)

> [occurrence 25, source lines 89–90] ⟦CLAIM:B-022⟪Replace the two-variable system $(x(t), a(t))$ with the **Single Autonomous Conservative Potential on $x \in [-1, 1]^N$ Alone**:
>   $$\boxed{V_{b,c}(x) := \Lambda_{b,c}\left(\sum_{m=1}^M b^{\widetilde{\mathcal{C}}_m(x)}\right) = \frac{1}{\ln b} \ln\left(\sum_{m=1}^M \exp\big((\ln b) \cdot \widetilde{\mathcal{C}}_m(x)\big)\right) \qquad \text{with } \ln b = 8 \ln M!}$$⟫:B-022⟧

Lean: `astra_softmax_lower`, `astra_softmax_upper`

Status note: ASI B-022. The potential V_{b,c} = log_b(sum b^{C_m}) is the Lean expression used; its base-e form is the same quantity.

## B-023 — `proved` (ledger row 1023)

> [occurrence 26, source lines 93–93] ⟦CLAIM:B-023⟪$$\nabla_x V_{b,c}(x) = \sum_{m=1}^M a_m^*(x) \nabla_x \widetilde{\mathcal{C}}_m(x) \qquad \text{where } a_m^*(x) := \frac{b^{\widetilde{\mathcal{C}}_m(x)}}{\sum_{k=1}^M b^{\widetilde{\mathcal{C}}_k(x)}} > 0 \quad \text{and} \quad \sum_{m=1}^M a_m^*(x) \equiv 1!$$⟫:B-023⟧

Lean: `bset_softmax_hasDerivAt`, `astra_softmax_weights_sum_one`

Status note: ASI B-023. The derivative of the soft-max along any coordinate is the weighted sum of the clause derivatives with weights summing to 1.

## B-024 — `proved` (ledger row 1024)

> [occurrence 27, source lines 95–96] ⟦CLAIM:B-024⟪Because $V_{b,c}(x)$ depends **ONLY on $x$** (there is no external time-varying $a(t)$!), its time derivative along $\dot{x} = -\nabla_x V_{b,c}(x)$ is:
>      $$\frac{d}{dt} V_{b,c}\big(x(t)\big) = \big\langle \nabla_x V_{b,c}(x), \, \dot{x} \big\rangle = -\big\|\nabla_x V_{b,c}(x)\big\|_2^2 \;\le\; \mathbf{0} \qquad (\text{ZERO RISE TERM!})!$$⟫:B-024⟧

Lean: `bset_gradient_flow_rate`

Status note: ASI B-024. Along x' = -grad V the rate of change is -|grad V|^2 <= 0; no memory variable enters.

## B-025 — `provedRefined` (ledger row 1025)

> [occurrence 28, source lines 97–98] ⟦CLAIM:B-025⟪under discrete Euler stepping $x_{t+1} = \text{clamp}_{[-1,1]}(x_t - h \nabla_x V_{b,c}(x_t))$ with step size $h \le \frac{1}{L_{\text{Lip}}}$ (where $L_{\text{Lip}} = \|\nabla^2 V_{b,c}\| \le \frac{3}{4} + 2\ln M$ by `pnp_dualbase_dioph_thm12`!), the projected gradient lemma guarantees:
>      $$V_{b,c}(x_{t+1}) - V_{b,c}(x_t) \;\le\; -\frac{1}{2 h} \|x_{t+1} - x_t\|_2^2 \;\le\; \mathbf{0} \qquad (\text{Survives the box clamp } 100\% \text{ — Solves Q35!})!$$⟫:B-025⟧

Lean: `layer43_thm3_projected_softmax_lyapunov_descent_survives_box_clamp_zero_rise`, `descent_lemma`, `astraB_projected_descent`, `soft_twin_inside`, `soft_twin_direction_norm`, `soft_twin_gradient_bound_fails`

Status note: A verified smoothness majorant gives projected descent. The proposed Euclidean constant fails along an interior direction for two disjoint clauses. GPT Astra · 2026-11-25T05:40:47Z.

## B-026 — `provedRefined` (ledger row 1026)

> [occurrence 29, source lines 100–101] ⟦CLAIM:B-026⟪$$\max_{m \in \{1,\dots,M\}} \widetilde{\mathcal{C}}_m(x) \;\le\; V_{b,c}(x) \;\le\; \max_{m \in \{1,\dots,M\}} \widetilde{\mathcal{C}}_m(x) + \frac{1}{8}$$
>      so descending $V_{b,c}(x) < \frac{1}{8}$ (or descending $E_1(x) < 1$ and running our Sequential Conditional-Expectation Decoder from Breakthrough A!) produces a **100% verified discrete 3-SAT solution**!⟫:B-026⟧

Lean: `astra_softmax_lower`, `astra_softmax_upper`, `astra_logb_pow8_self`, `astra_softmax_gap_eighth`, `astraB_soft_threshold_unreachable`, `astraB_soft_formula_sat_iff`

Status note: The sandwich holds. At b=M^8 the advertised strict soft target below 1/8 is unattainable for M>=2. The repaired strict target characterizes satisfiability. GPT Astra · 2026-11-25T05:40:47Z.

## B-027 — `proved` (ledger row 1027)

> [occurrence 30, source lines 108–109] ⟦CLAIM:B-027⟪Because every 3-SAT clause $\widetilde{\mathcal{C}}_m(x)$ with 3 distinct variables is **multilinear**, its pure second partial derivatives vanish identically:
>   $$\frac{\partial^2 \widetilde{\mathcal{C}}_m(x)}{\partial x_i^2} \equiv 0 \quad \forall i, m \implies \text{Tr}\big(\nabla^2_x E_a(x)\big) = \sum_{i=1}^N \frac{\partial^2 E_a(x)}{\partial x_i^2} \equiv \mathbf{0}!$$⟫:B-027⟧

> [occurrence 36, source lines 154–154] ⟦CLAIM:B-027|REPEAT:2⟪In Sheet 003 (`pnp_theory_thm4`–`6`), we proved that for every 3-SAT formula with distinct variables per clause, $\frac{\partial^2 \widetilde{\mathcal{C}}_m}{\partial x_i^2} \equiv 0$, so $\text{Tr}(\nabla^2_x V_a(x)) = \Delta_x V_a(x) \equiv 0$ (and with radial repulsion $-\frac{\lambda}{2}\|x\|^2$, $\text{Tr}(\nabla^2_x \widetilde{V}_a(x)) = -N\lambda < 0$ at **every** point $x \in (-1, 1)^N$!).⟫:B-027|REPEAT:2⟧

Lean: `astra_energy_harmonic_coord`, `astra_energy_laplacian_zero`, `bset_energy_coord_second_deriv_zero`

Status note: ASI B-027. Pure second derivatives vanish (constant first derivative in each coordinate) and the discrete Laplacian is zero. The radial-repulsion trace -N lambda is plain algebra and is not in the model.

## B-028 — `provedRefined` (ledger row 1028)

> [occurrence 31, source lines 110–111] ⟦CLAIM:B-028⟪Meanwhile, at the origin $x = 0$ (or any interior critical point where $\nabla_x E_a(x) = 0$ while some clause $m$ has $d_3 > 0$), the off-diagonal mixed partial derivative is:
>   $$H_{i_1, i_2}(x) = \frac{\partial^2 E_a(x)}{\partial x_{i_1} \partial x_{i_2}} = \sum_{m \ni \{i_1, i_2\}} a_m \frac{q_{m,1} q_{m,2}}{4} \left(\frac{1 - q_{m,3} x_{i_3}}{2}\right) \neq 0!$$⟫:B-028⟧

Lean: `astra_energy_bilinear`, `astra_pair_flip_second_difference`, `clauseMixed`, `wMixed`, `wMixed_eq_weighted_sum`, `wMixed_eq_sum_over_occ`, `clauseMixed_eq_zero_of_not_mem`, `clauseMixed_closed_form_01`, `clauseMixed_closed_form_02`, `clauseMixed_closed_form_12`, `clauseMixed_closed_form_all_slots`, `doubleParity_all_pair_coefficients_vanish`

Status note: ASI B-028. Bilinearity with mixed coefficient H_ij is proved. The closed formula for H_ij as a weighted sum over clauses, and its nonvanishing, are not formalised. Fable 2026-11-25 (§79): THE CLOSED FORM IS PROVED, exactly as the sheet writes it, for every slot pair of every clause, all N, all M, every weight vector and EVERY point - no critical-point hypothesis is needed (clauseMixed_closed_form_all_slots), with the sum restricted to the clauses containing the variable (wMixed_eq_sum_over_occ) because the others contribute zero. The sheet's final assertion H != 0 is REFUTED: §77 exhibits a satisfiable formula at energy exactly 1 where every pair coefficient vanishes.

## B-029 — `proved` (ledger row 1029)

> [occurrence 32, source lines 112–114] ⟦CLAIM:B-029⟪Whenever **any single off-diagonal entry $H_{ij}(x) \neq 0$** is non-zero, choosing the **2-sparse pair vector $v := e_i - \text{sign}(H_{ij}) e_j$** (which only touches 2 coordinates $i$ and $j$ in $O(1)$ time!) gives quadratic Taylor energy change (`pnp_rh_qudit_thm1`):
>   $$v^T H(x) v = \underbrace{H_{ii}}_{=\,0} + \underbrace{H_{jj}}_{=\,0} - 2 \, \text{sign}(H_{ij}) H_{ij} = \mathbf{-2 |H_{ij}(x)| < 0}!$$
>   Stepping $x \mapsto x + \eta (e_i - \text{sign}(H_{ij})e_j)$ strictly decreases $E_a(x)$ by $-\eta^2 |H_{ij}(x)| < 0$ in **$O(1)$ time** even when the first-order gradient $\nabla_x E_a(x) = 0$ is identically zero!⟫:B-029⟧

Lean: `astra_pair_flip_negative_curvature`, `astra_pair_flip_second_difference`

Status note: ASI B-029. A sign tau = +-1 makes the pair-flip curvature exactly -2|H_ij|; the step lowers the energy by eta^2 |H_ij|.

## B-030 — `provedRefined` (ledger row 1030)

> [occurrence 34, source lines 144–144] ⟦CLAIM:B-030⟪Proving that $E_1(x(t)) < 1$ is reached within $c(n+m)^k + c$ steps from the deterministic centroid start $x(0) = 0$ (or from measure $\ge 1/2$) is **Keystone PNP-1**. It holds unconditionally whenever the trajectory’s active gradient + 2-sparse Hessian energy drop per epoch satisfies $\Delta E_1 \ge (n+m)^{-k}$ (`pnp_theory_thm8`).⟫:B-030⟧

Lean: `astraB_uniform_drop_forces_hit`, `shield_refutes_half_volume`, `astraB_doubleParity_flow_never_hits`, `keystone_reduces_to_per_epoch_drop`, `keystone_epochs_bounded_by_M_times_poly`, `keystone_from_average_drop`, `keystone_epochs_from_average_drop`, `keystone_epochs_le_M_at_drop_one_eighth`, `average_drop_of_per_epoch_drop`, `keystone_hypothesis_requires_satisfiability`, `bset_decoder_zero_violations`, `totalEnergy_origin`, `softmax_sublevel_strictly_larger`, `SparseDropConstant`, `sparseDropConstant_false`, `flipTrap_interior_drop_small`, `SparseDropSizeBound`, `sparseDropSizeBound_false`

Status note: A positive uniform drop before the target bounds hitting time. Canonical first-order half-volume convergence is false. A preprocessed higher-order method requires its own drop proof. GPT Astra · 2026-11-25T05:40:47Z. Fable 2026-11-25: Keystone PNP-1 is REDUCED to a local quantity and then WEAKENED to an amortized one. A drop of 1/P per epoch while the energy is at least 1 gives energy < 1 within M*ceil(P) epochs from the centroid (energy exactly M/8), and the decoder then returns an exact solution; the per-epoch hypothesis is subsumed by the AVERAGE drop (average_drop_of_per_epoch_drop), which brings the energy below 1 within ceil(M/(8d)) epochs - exactly M epochs at d = 1/8. Also proved: the hypothesis REQUIRES satisfiability, since the eight-clause cube has energy identically 1 on all of R^3 and admits no drop anywhere (keystone_hypothesis_requires_satisfiability). OPEN: the amortized drop. Astra's shield (Astra's §68) refutes the FIXED-parameter half-volume reading, so what survives of Path PNP-1 is this amortized form, whose dynamics may depend on N. Fable 2026-11-25 (§80): the amortized drop now has a closed form per epoch (softSweep_full_epoch_drop), so the open inequality is a lower bound on the met slopes - the coordinate form of the Polyak-Lojasiewicz question. Fable 2026-11-25 (§81): the amortized drop must be measured in the TOTAL energy, not in the soft-max potential - the centroid lies in {Phi < 1} while E = M/8 >= 1 (softmax_sublevel_strictly_larger), so a potential-descent route cannot close this row by itself. Fable 2026-11-26T01:10:00Z (§96): the positive uniform drop is now REFUTED outright rather than left unproved. For every c > 0 there is a strictly interior point of a satisfiable instance, of energy at least one half, at which no at-most-three-coordinate box move lowers the energy by c. A hitting-time bound from a uniform drop therefore has no instance-independent form. Fable 2026-11-26T01:40:00Z (§98): the refutation also covers any SIZE-DEPENDENT drop. A bound f N M > 0 allowed to shrink like 1/poly(N,M) is refuted as well, because the witness instance is fixed at eight variables and nine clauses and the free parameter is the distance to the wall.

## B-031 — `proved` (ledger row 1031)

> [occurrence 35, source lines 149–150] ⟦CLAIM:B-031⟪Suppose the flow reaches an interior point $x \in [-1, 1]^N$ with $E_1(x) = \sum_{m=1}^M \widetilde{\mathcal{C}}_m(x) < 1$. Then by **`layer43_thm1` & `layer43_thm2` (Sequential Conditional-Expectation Pinning)**, in $N$ deterministic coordinate-pinning steps (costing $2NM$ evaluations), we construct a corner $s^* \in \{-1, +1\}^N$ where $E_1(s^*) \le E_1(x) < 1$. Because $E_1(s^*) \in \mathbb{N}$ is a non-negative integer on $\{-1, +1\}^N$, $E_1(s^*) < 1 \implies E_1(s^*) = 0 < 1/8$!
>   * **Therefore, reaching $E_1(x) < 1$ and reaching $E_1(s^*) = 0 < 1/8$ are 100% POLYNOMIALLY EQUIVALENT!**⟫:B-031⟧

Lean: `bset_decoder_zero_violations`

Status note: ASI B-031. Energy < 1 gives a zero-violation vertex, so reaching energy < 1 and reaching a solution are equivalent up to the (unmodelled) O(NM) rounding.

## B-032 — `partlyProved` (ledger row 1032)

> [occurrence 37, source lines 155–155] ⟦CLAIM:B-032⟪By the **Stable Manifold Theorem (Smale / Shub)**, because every non-solution critical point $x_{\text{crit}}$ has at least one strictly negative Hessian eigenvalue $\mu_{\min} \le -\lambda < 0$ (`pnp_theory_thm6`), its stable manifold $W^s(x_{\text{crit}})$ has **codimension $\ge 1$ (dimension $\le N - 1$)** in $\mathbb{R}^N$, and therefore has **Lebesgue measure ZERO** in $[-1, 1]^N$!⟫:B-032⟧

Lean: `astraB_xor_ray_flat_through_order_two`, `shield_snap_orbit`, `shield_rest_fixed`, `shield_positive_wrong_basin`

Status note: The XOR stationary example has zero second directional derivatives. A positive-volume box converges to a single wrong full-state fixed point of the clipped discrete dynamics. The conditional smooth hyperbolic stable-manifold theorem is separate. GPT Astra · 2026-11-25T05:40:47Z.

## B-033 — `proved` (ledger row 1033)

> [occurrence 38, source lines 159–159] ⟦CLAIM:B-033⟪If variable $x_i$ has non-zero signed degree $d_i^{\text{signed}} := \sum_{m \ni i} a_m q_{m,i} \neq 0$ ($|d_i^{\text{signed}}| \ge 1$), then at the origin $x = 0$, the first-order force is $|F_i(0)| = \frac{1}{8}|d_i^{\text{signed}}| \ge \frac{1}{8}$, which moves $x_i(t)$ out of the $\varepsilon$-ball in **$O(\varepsilon) = O(1)$ time** (and under linearized exponential growth $\dot{x}_i = \lambda x_i$ from initial offset $\varepsilon$, in time $t = \lambda^{-1}\ln(1/\varepsilon) = O(\mathcal{L}_{b,c}(1/\varepsilon))$ independent of $N$!).⟫:B-033⟧

Lean: `force_at_origin_eq_signed_degree`, `origin_force_at_least_eighth`, `origin_escape_time_order_epsilon`, `trap_release_time_logarithmic`

Status note: ASI B-033. At the origin the force is (weight/8) times the signed degree, proved. The escape-time statements need a flow model. Fable 2026-11-25 (§79): completed. The force at the origin is alpha/8 times the signed degree (exact), it is at least 1/8 whenever the signed degree is at least 1 in absolute value and the memory weight is at least 1 (origin_force_at_least_eighth), and the linearised motion leaves the eps-ball by time 8*eps, i.e. in O(eps) = O(1) time (origin_escape_time_order_epsilon); the exponential-growth variant is the logarithmic release time of §75, in dual-base form with b and c named.

## B-034 — `provedRefined` (ledger row 1034)

> [occurrence 39, source lines 160–160] ⟦CLAIM:B-034⟪By **`pnp_rh_qudit_thm1` & `thm15`**, the off-diagonal Hessian entry at $x = 0$ is $|H_{i_1, i_2}(0)| \ge \frac{1}{8}$ (or $\frac{1}{4}$ on NAE-3-SAT!), so our **$O(1)$ 2-Sparse Hessian Pair-Flip $x \mapsto x + \eta(e_i - \text{sign}(H_{ij})e_j)$** jumps out of the $\varepsilon$-ball around the origin in **1 SINGLE STEP**!⟫:B-034⟧

Lean: `astra_pair_flip_negative_curvature`, `astraB_xor_ray_flat_through_order_two`, `astraB_doubleParity_pair_obstruction`, `pair_flip_escapes_stuck_balanced_centroid`, `symmetricF_energy`, `symmetricF_balanced`, `pair_flip_strict_decrease`, `astraB_xor_two_coordinate_plateau`, `astraB_xor_diagonal_escape`, `doubleParity_all_pair_coefficients_vanish`, `doubleParity_diagonal_escape`

Status note: A nonzero mixed coefficient gives a quadratic escape under the stated feasibility and stationarity assumptions. All such coefficients can vanish at the centroid. GPT Astra · 2026-11-25T05:40:47Z. Fable 2026-11-25: the EXISTENTIAL reading is proved - on the balanced two-clause system the first-order flow never leaves the centroid for any parameters, yet one two-coordinate step lowers the energy from 1/4 to (1-eta^2)/4. The sheet's UNIVERSAL reading |H_ij(0)| >= 1/8 is REFUTED twice: the XOR gadget has energy 1/2 on the whole plateau through the centroid, and the SATISFIABLE double-parity formula has energy exactly 1 at the centroid with EVERY pair coefficient zero (doubleParity_all_pair_coefficients_vanish), where only the three-coordinate diagonal step escapes (energy 1 - t^3, doubleParity_diagonal_escape).

## B-035 — `receipt` (ledger row 1035)

> [occurrence 40, source lines 164–164] ⟦CLAIM:B-035⟪If you rely on a measure $\ge 1/2$ random-start hypothesis without specifying an explicit deterministic start list, it yields `NP ⊆ RP` (or `NP ⊆ BPP`). Because `Mathlib v4.34.1` has `Turing.TM2` (deterministic multi-tape Stack/Turing machine) and **no** probabilistic Turing machine library, **we do NOT route through `NP ⊆ RP`!**⟫:B-035⟧

Lean: — (none)

Status note: ASI B-035. Remark about the availability of a probabilistic Turing machine in Mathlib; recorded, not a theorem.

## B-036 — `proved` (ledger row 1036)

> [occurrence 42, source lines 170–170] ⟦CLAIM:B-036⟪Every strict finite-time hit from a real start has a rational start that hits at the same tick. If every relevant formula succeeds on at least half of one shared finite grid, then a single list of at most $3m(n+1)+1$ starts hits every formula with $n$ variables and $m$ clauses.⟫:B-036⟧

Lean: `simultaneous_finite_grid_hitting`

Status note: ASI B-036. Finite-grid hitting lemma (Astra, Q6): a short list of seeds hits every formula when each fails on less than a counting budget.

## B-037 — `proved` (ledger row 1037)

> [occurrence 43, source lines 171–171] ⟦CLAIM:B-037⟪The existence of a list of size $3m(n+1)+1$ hitting all formulas of size $(n, m)$ is Adleman’s 1978 `BPP ⊆ P/poly` union-bound argument over the $\binom{8\binom{n}{3}}{m} \le 2^{3m\log_2(2n)}$ formulas of size $(n, m)$!⟫:B-037⟧

Lean: `bset_formula_count`, `Formula3.card_all`

Status note: ASI B-037. The number of 3-CNFs of size (n,m) is (2n)^(3m) = 2^(3m log_2 (2n)).

## B-038 — `definitionEncoded` (ledger row 1038)

> [occurrence 44, source lines 173–173] ⟦CLAIM:B-038⟪By using the Single Deterministic Centroid Start $S_n := \{ (0, 0, \dots, 0) \}$ (plus the $N$ single-variable basis starts $\{\pm \frac{1}{2} e_i\}_{i=1}^N$, size $|S_n| = 2N + 1$)!⟫:B-038⟧

Lean: — (none)

Status note: ASI B-038. Definition of the start set {0} plus the 2N half-basis points; its size 2N+1 is by construction.

## B-039 — `provedRefined` (ledger row 1039)

> [occurrence 45, source lines 175–175] ⟦CLAIM:B-039⟪at the centroid $x(0) = 0$, every literal defect is $1/2$, so every clause is equally visible ($\widetilde{\mathcal{C}}_m(0) = 1/8$), and combining the first-order gradient $\nabla E_a(0)$ with our **$O(1)$ 2-Sparse Hessian Pair-Flip (`pnp_rh_qudit_thm1`)** and **Sequential Conditional-Expectation Pinning (`layer43_thm1`–`2`)** deterministically breaks symmetry from $x(0) = 0$!⟫:B-039⟧

Lean: `astraB_doubleParity_pair_obstruction`, `star_strict_move_all_primary`, `bset_decoder_zero_violations`, `pair_flip_escapes_stuck_balanced_centroid`, `pair_flip_strict_decrease`, `astraB_xor_two_coordinate_plateau`, `force_at_origin_eq_signed_degree`, `pair_escape_not_universal_on_satisfiable`, `doubleParity_all_pair_coefficients_vanish`, `doubleParity_diagonal_escape`

Status note: The centroid and two-coordinate descent can stall, and strict descent can need arbitrarily many primaries. Decoding below one is proved. Completeness with pinning or preprocessing is open. GPT Astra · 2026-11-25T05:40:47Z. Fable 2026-11-25: deterministic symmetry breaking from the centroid is proved on a balanced witness, and in general, wherever the mixed coefficient is nonzero ONE of the two antipodal two-coordinate steps lowers the energy by at least |H| s^2, with no critical-point hypothesis (pair_flip_strict_decrease). The remaining universal reading - that on every satisfiable instance SOME pair has a nonzero mixed coefficient - is now REFUTED: the satisfiable double-parity formula has energy exactly 1 at the centroid and every pair coefficient zero there, while the three-coordinate diagonal step escapes in one move. So the escape arity is exactly 3 on that instance and k = 2 cannot be the general rule.

## B-040 — `openMatter` (ledger row 1040)

> [occurrence 46, source lines 180–180] ⟦CLAIM:B-040⟪Prove the polynomial operation count $T_{\text{RAM}}(N) \le C \cdot N^k$ on our concrete computable functional transition step `tickStep : State N M → State N M` (`Nat.iterate tickStep K init_state`), where each `tickStep` performs an explicit finite list of bounded-bit-width `Int` / `Rat` additions and multiplications (`pnp_theory_thm6` / `pnp_theory_thm13`).⟫:B-040⟧

Lean: — (none)

Status note: ASI B-040. OPEN: explicit machine model for the discrete flow (tickStep cost) is not formalised.

## B-041 — `openMatter` (ledger row 1041)

> [occurrence 47, source lines 181–181] ⟦CLAIM:B-041⟪Pair it with the single clean interface `PolynomialTimeComputable f` (relating functional composition of `Int`/`BitVec` primitives to `TM2` step bounds via `Q16`/`Q51`), so `FlowPolynomialConvergence → PequalsNP` compiles cleanly with zero `TM2` assembly bloat!⟫:B-041⟧

Lean: — (none)

Status note: ASI B-041. OPEN: interface relating the flow to PequalsNP via a polynomial-time-computable predicate is not formalised.

## B-042 — `proved` (ledger row 1042)

> [occurrence 48, source lines 185–185] ⟦CLAIM:B-042⟪On a random/expander 3-XORSAT formula encoded as 4-clause 3-CNF ($x_i \oplus x_j \oplus x_k = b_m$), at the centroid $x = 0$ the 4 clauses of each XOR constraint cancel each other’s first-order gradients **and** second-order Hessians identically ($\sum_{c \in \text{XOR}} \widetilde{\mathcal{C}}_c(x) = \frac{1}{2} - \frac{1}{2} q_1 q_2 q_3 x_1 x_2 x_3$, whose gradient AND Hessian both vanish at $x = 0$!). Thus pure first/second-order local flow without `Construct 2 (GF(2))` is trapped by the **Degree-3 Cheeger / SoS Parity Barrier (`pnp_unified_thm17`)**!⟫:B-042⟧

> [occurrence 83, source lines 303–303] ⟦CLAIM:B-042|REPEAT:2⟪As noted in `Q8`, a 4-clause 3-CNF encoding of a 3-XOR constraint $x_1 \oplus x_2 \oplus x_3 = b$ sums to $\sum_{c=1}^4 \widetilde{\mathcal{C}}_c(x) = \frac{1}{2}\big(1 \pm x_1 x_2 x_3\big)$, which at $x = 0$ has value $\frac{1}{2}$, zero gradient $\nabla = 0$, and zero Hessian $\nabla^2 = 0$.⟫:B-042|REPEAT:2⟧

Lean: `bset_xor_block_energy_even`, `bset_xor_block_energy_odd`, `bset_xor_mixed_difference`, `astraB_xor_energy`, `xorGadget_parity_barrier`, `xorGadget_zero_gradient_at_origin`, `astraB_xor_diagonal_escape`, `doubleParity_diagonal_escape`

Status note: ASI B-042. The four XOR clauses sum to (1 +- x1 x2 x3)/2: value 1/2, zero gradient and zero mixed Hessian at the origin. The statement about the parity barrier (pnp_unified_thm17) is not formalised. Fable 2026-11-25 (§80): the parity barrier is now stated and proved exactly. On the XOR gadget, at EVERY box point with some coordinate zero - the centroid included - the energy is exactly 1/2, moving any single coordinate changes nothing, and every pair coefficient vanishes (xorGadget_parity_barrier); the gadget is satisfiable, so no first- or second-order local rule can escape, and only a three-coordinate move does.

## B-043 — `proved` (ledger row 1043)

> [occurrence 49, source lines 186–186] ⟦CLAIM:B-043⟪Those exact expander 3-XORSAT formulas are solved in **$O(N^3 / 64)$ steps (`1 tick` in our Rust monolith `Gate R-07`!)** because Gaussian elimination over $\mathbb{F}_2$ annihilates the parity core (`pnp_unified_thm2`)!⟫:B-043⟧

Lean: `gf2_word_operation_count`, `packed_xor_one_word_op`, `packed_parity_three_word_ops`, `GF2System.addRow_sat_iff`, `GF2System.unit_row_pins_variable`, `gf2_word_count_dual_base_degree_three`

Status note: ASI B-043. OPEN: the cost O(N^3/64) of GF(2) elimination on a word machine is not formalised. Fable 2026-11-25 (§79 audit): proved in the word-operation model, which is now fully named: one native XOR of two 64-bit words is ONE operation (packed_xor_one_word_op), a packed row parity is THREE (packed_parity_three_word_ops), elimination preserves the solution set (addRow_sat_iff) and a collapsed row pins its variable, and the whole elimination costs at most N*N*ceil(N/64) <= N^3/64 + N^2 word operations for every N (gf2_word_operation_count). What is a modelling choice - and is stated as one - is charging one machine step per word operation.

## B-044 — `partlyProved` (ledger row 1044)

> [occurrence 50, source lines 190–190] ⟦CLAIM:B-044⟪If a constant-size satisfiable 3-SAT gadget $G_0$ on $n_0$ variables has $1$ satisfying assignment $u^* \in \{-1,1\}^{n_0}$ and $1$ strict Hamming local minimum (trap) $u_{\text{trap}} \in \{-1,1\}^{n_0}$ (where flipping any single bit increases the number of violated clauses), then taking the **disjoint union of $k = N / n_0$ independent copies** $\Phi_N = G_0^{(1)} \land G_0^{(2)} \land \dots \land G_0^{(k)}$ gives a **satisfiable** formula with $(u^*, \dots, u^*)$ as a solution and **$2^k - 1 = 2^{N / n_0} - 1 = 2^{c N} - 1$ strict non-solution Hamming local minima** (choosing $u_{\text{trap}}$ on any non-empty subset of the $k$ gadgets!) (`layer43_thm4` below)!⟫:B-044⟧

> [occurrence 98, source lines 349–349] ⟦CLAIM:B-044|REPEAT:2⟪the **Disjoint-Union $2^k$ Trap Multiplicity (`Q9`)**⟫:B-044|REPEAT:2⟧

Lean: `bset_disjoint_union_traps`, `astraB_trapCopies_energy`, `astraB_trapCopies_count_nonsolutions`, `astraB_trapCopies_naive_rest`, `astra43_guard_strict_neighbors`

Status note: A concrete ordered 3-CNF has an exact positive strict Hamming-minimum count and projected rest vertices at unit weights. This count alone does not transfer to adaptive memories or all move rules. GPT Astra · 2026-11-25T05:40:47Z. Group B review: The 31-clause radius-three obstruction is a stronger local barrier on a different witness; adaptive-memory escape remains separate.

## B-045 — `proved` (ledger row 1045)

> [occurrence 51, source lines 192–192] ⟦CLAIM:B-045⟪in both the continuous flow and the Lagrange memory flow, the $k$ disjoint copies evolve **in parallel and independently**—escaping the trap on all $k$ copies simultaneously in the **same time $T(n_0) = O(1)$ as a single copy**, rather than $2^k$ sequential steps!⟫:B-045⟧

Lean: `flowCopies`, `flowCopies_energy`, `flowCopies_force`, `flowCopies_autonomous`, `flowCopies_parallel_escape`, `flowCopies_sat`

Status note: ASI B-045. OPEN: parallel independent evolution of the copies needs a flow model for disjoint unions. Fable 2026-11-25 (§79), on GPT Astra's §66 disjoint-copy model: the k copies DO evolve in parallel and independently - the k-copy flow restricted to any block is exactly the single-copy flow at the same epoch (flowCopies_autonomous) - so if the single copy is below energy 1 at epoch T then the k-copy system is below k at the SAME T (flowCopies_parallel_escape), for every k > 0, every parameter triple and every start. No 2^k sequential factor appears.

## B-046 — `proved` (ledger row 1046)

> [occurrence 52, source lines 196–197] ⟦CLAIM:B-046⟪At any wrong Boolean corner $x_{\text{trap}} \in \{-1, +1\}^N$ where clause $m$ is violated ($\widetilde{\mathcal{C}}_m(x_{\text{trap}}) = 1$) and variable $x_i \in C_m$ is held against the wall by $d_i$ satisfied neighboring clauses of total weight $A_{\text{nbr}} \le d_i \cdot 1 \le 3 M = O(N)$, the memory weight $a_m(t)$ grows at rate $\dot{a}_m \ge \gamma(1 - \delta) > 0$ (`one_univ_pnp_thm9`)—or under exponential inflation $\dot{a}_m = \gamma a_m(1 - \delta)$, reaches $a_m(t) > A_{\text{nbr}} \le N^2$ in time:
>   $$t_{\text{escape}} \;\le\; \frac{\mathcal{L}_{b,c}(A_{\text{nbr}})}{\gamma (1 - \delta)} \;\le\; \frac{2 \, \mathcal{L}_{b,c}(N)}{\gamma (1 - \delta)} = O\left(\frac{\ln N}{\gamma}\right)!$$⟫:B-046⟧

Lean: `bset_memory_escape_time`, `claim017_exponential_memory_exceeds_any_level`, `trap_release_time_logarithmic`, `trap_competing_weight_bound`, `claim017_memory_dominance_forces_flip`, `memExp`

Status note: ASI B-046. Exponential growth a0 e^{rt} exceeds any A after time log_e(A/a0)/r (proved). The specific neighbour-weight bounds and ODE of the clause are not formalised. Fable 2026-11-25: both missing pieces are proved. The competing weight at a trapped vertex is at most 3*M*A (so 3*M*N^2 under the sheet's clamp, trap_competing_weight_bound), and the release time is explicit and LOGARITHMIC in that ceiling: B < a0*exp(kappa*T) at T = (L_{b,c}(B/a0) + 1)/kappa, with both the variable base b and the constant base c named.

## B-047 — `proved` (ledger row 1047)

> [occurrence 53, source lines 198–198] ⟦CLAIM:B-047⟪under our **Closed-Form Variable-Base Soft-Max $V_{b,c}(x)$ at $b = M^8$ (`Breakthrough B`)**, the weight $a_m^*(x) = \frac{b^1}{b^1 + (M-1)b^0} = \frac{M^8}{M^8 + M - 1} > 1 - M^{-7}$ is **instantaneously $> \frac{1}{2}$ at $t = 0$ ($0$ waiting ticks for memory inflation!)** (`layer43_thm5` below)!⟫:B-047⟧

Lean: `bset_weight_complement_lt`, `layer43_thm5_closed_form_softmax_instantaneous_dominant_weight_at_t_zero`, `astra_weight_above_half_pow8`, `softMax_dominant_weight_quantitative`, `astra_softmax_weights_sum_one`

Status note: ASI B-047. The weight M^8/(M^8+M-1) is > 1/2 and its complement is < M^-7 for every real M >= 1. Fable 2026-11-25: the sheet's quantitative form is proved too - a* = b/(b + M - 1) >= 1 - M^(-7) at b = M^8, for every real M >= 2.

## B-048 — `partlyProved` (ledger row 1048)

> [occurrence 54, source lines 202–202] ⟦CLAIM:B-048⟪$\kappa(N) := \sup_{x \in [-1,1]^N, \, a \in [1, A_{\max}]^M} \|DF(x, a)\|_\infty$. Under our Projective Memory Clamp $A_{\max} = N^2$ and Degree-3 Variable Splitting (`one_univ_pnp_thm10`), **$\kappa(N) \le 3 N^2$ is strictly polynomial at ALL densities (including $\alpha = 4.267$)**; and under our Closed-Form Variable-Base Soft-Max $V_{b,c}(x)$ at $b = M^8$ (`pnp_dualbase_dioph_thm12`), **$\kappa(N) \le \frac{3}{4} + 2\ln M = O(\ln N)$ is strictly logarithmic**!⟫:B-048⟧

Lean: `soft_twin_gradient_bound_fails`, `soft_no_uniform_curvature_bound`, `softMax_potential_lipschitz_on_box`, `softMax_lipschitz`, `softMax_shift_mono`, `claim031_clause_energy_lipschitz`, `claim031_force_lipschitz_three_M_N_sq`

Status note: The stated Euclidean soft curvature bound has a two-clause counterexample and curvature can grow with clause count. The degree-reduced full memory Jacobian assertion is separate. GPT Astra · 2026-11-25T05:40:47Z. Fable 2026-11-25: a force bound for the soft-max potential is now proved - it is 1-Lipschitz in the clause energies (softMax_lipschitz; every base b > 1, no calculus and no Hessian), hence 3/2-Lipschitz in the sup norm on the box. The sheet's constants are NOT what the proof gives: the proved sup-norm constant is 3/2, three times the claimed B_F <= 1/2, and the Hessian bounds (kappa <= 3N^2, and 3/4 + 2 log_e M) remain open.

## B-049 — `partlyProved` (ledger row 1049)

> [occurrence 55, source lines 203–203] ⟦CLAIM:B-049⟪The number of fixed-point fractional bits $F$ required so that per-step rounding error $2^{-F}$ is smaller than $\frac{1}{4}\Delta t \cdot \min_{\text{step}} \|\nabla V\|$. When $\Delta t = \Theta(N^{-3})$ and minimum active force before the $E_1 < 1$ threshold is $\Omega(N^{-k})$, **$B(N) = (k + 3)\lceil\log_2 N\rceil + 4 = O(\log N)$ bits** (fitting in a single 64-bit integer register `i64` for all $N \le 10^6$!).⟫:B-049⟧

Lean: `astraB_precision_over_word`, `astraB_threshold_requires_margin`

Status note: The advertised word-size extrapolation has an arithmetic counterexample. Solver-wide precision needs a certified positive force and decoding margin. GPT Astra · 2026-11-25T05:40:47Z.

## B-050 — `partlyProved` (ledger row 1050)

> [occurrence 56, source lines 220–220] ⟦CLAIM:B-050⟪By **`pnp_theory_thm1`**, any problem solved by a `PolynomiallyBoundedPhysicalSystem` has total Turing-Machine simulation bit-operations bounded by $T_{\text{TM}}(N) \le N^{c_{\text{space}} + c_{\text{time}} + 2 c_{\text{precision}}} \in P$!⟫:B-050⟧

Lean: `PolynomiallyBoundedPhysicalSystem`, `PolynomiallyBoundedPhysicalSystem.simulation_bound`

Status note: ASI B-050. The structure is encoded and active*ticks*bits^2 <= N^(c_space+c_time+2c_precision) is proved. Treating that product as the Turing-machine cost is a modelling assumption.

## B-051 — `receipt` (ledger row 1051)

> [occurrence 57, source lines 223–223] ⟦CLAIM:B-051⟪`PequalsNP` is the ultimate target node of the repository, governed by our 5-Path Decision Router (`pnp_theory_thm16`): proved if `Keystone_PNP1` (or `PNP2`/`PNP3`) holds, and refuted if `Keystone_C5_ExponentialConductanceBarrier` holds.⟫:B-051⟧

Lean: — (none)

Status note: ASI B-051. Description of the decision router; prose.

## B-052 — `openMatter` (ledger row 1052)

> [occurrence 58, source lines 227–227] ⟦CLAIM:B-052⟪Relativization is evaded because our flow differentiates the **white-box degree-3 multilinear syntax** ($\partial_{x_i}^2 \widetilde{\mathcal{C}}_m \equiv 0$), which does not exist for a black-box degree-$N$ oracle.⟫:B-052⟧

Lean: — (none)

Status note: ASI B-052. OPEN: relativization evasion is a meta-mathematical claim not formalised.

## B-053 — `openMatter` (ledger row 1053)

> [occurrence 59, source lines 228–228] ⟦CLAIM:B-053⟪Natural Proofs are evaded because degree-3 polynomials occupy a measure-zero fraction $2^{O(N^3) - 2^N} \to 0$ of all Boolean truth tables (violating "Largeness"), and because Natural Proofs only block lower-bound proofs, not constructive algorithms!⟫:B-053⟧

Lean: — (none)

Status note: ASI B-053. OPEN: natural-proofs evasion (largeness) is not formalised.

## B-054 — `openMatter` (ledger row 1054)

> [occurrence 60, source lines 229–229] ⟦CLAIM:B-054⟪Algebrization is evaded by combining real Archimedean positivity ($E_1(x) < 1$ + conditional-expectation rounding) with $\mathbb{F}_2$ Gaussian elimination (`Construct 2`).⟫:B-054⟧

Lean: — (none)

Status note: ASI B-054. OPEN: algebrization evasion is not formalised.

## B-055 — `openMatter` (ledger row 1055)

> [occurrence 61, source lines 230–230] ⟦CLAIM:B-055⟪GCT represents the exact algebraic-geometric dual (Path C-4) testing whether the Segre rank-1 projection in $\mathbb{R}^{D_3(N)}$ has a representation-theoretic obstruction.⟫:B-055⟧

Lean: — (none)

Status note: ASI B-055. OPEN: GCT correspondence is not formalised.

## B-056 — `receipt` (ledger row 1056)

> [occurrence 62, source lines 233–233] ⟦CLAIM:B-056⟪The canonical candidate hard family $\Phi_N$ for Path C-5 is the **Random / Ramanujan-Expander 3-SAT + 4-XORSAT Hybrid Family at Density $\alpha = 4.267$** (where 4-XORSAT parity constraints $x_{i_1}\oplus x_{i_2}\oplus x_{i_3}\oplus x_{i_4} = b$ have degree $4$ when expanded into 8 clauses of 3-SAT via an auxiliary variable, testing whether degree-3 `GF(2)` extraction + harmonic flow can break degree-4 expander parity without $2^{\Omega(N)}$ degree blow-up).⟫:B-056⟧

Lean: — (none)

Status note: ASI B-056. Proposal of a candidate hard family; no proposition to prove.

## B-057 — `openMatter` (ledger row 1057)

> [occurrence 63, source lines 236–236] ⟦CLAIM:B-057⟪This is the **Cook-Levin / Pippenger-Fischer Tableau Theorem (1971/1979)**: unrolling $T(N) \le N^c$ steps of a `TM2` machine over at most $T(N) \le N^c$ visited tape cells produces an $N^c \times N^c$ spacetime grid of local transition cells, each of constant gate size $O(|\Gamma| + |Q|) = O(1)$, totaling $O(N^{2c})$ Boolean gates!⟫:B-057⟧

Lean: — (none)

Status note: ASI B-057. OPEN: the Turing-machine tableau theorem (machine half of Cook-Levin) is not in Lean.

## B-058 — `openMatter` (ledger row 1058)

> [occurrence 64, source lines 239–239] ⟦CLAIM:B-058⟪Proved by **Urquhart (1987, *J. ACM* 34)** and **Ben-Sasson & Wigderson (2001, *J. ACM* 48, *Short Proofs Are Narrow—Resolution Made Simple*)**: on an expander graph $G = (V, E)$ with expansion constant $c > 0$, any Resolution refutation of a Tseitin parity formula requires clause width $w \ge c |V| = \Omega(N)$, hence size $S \ge 2^{\Omega((w - 3)^2 / N)} = 2^{\Omega(N)}$. (And as we proved in `pnp_unified_thm2`, Construct 2’s `GF2BitMatrix` bypasses Resolution completely and solves Tseitin formulas in **$O(N^3 / 64)$**!).⟫:B-058⟧

Lean: — (none)

Status note: ASI B-058. OPEN: Urquhart and Ben-Sasson-Wigderson resolution lower bounds are not in Lean.

## B-059 — `openMatter` (ledger row 1059)

> [occurrence 65, source lines 242–242] ⟦CLAIM:B-059⟪Proved by **Achlioptas-Coja-Oghlan (2008)** and **Ibrahimi-Kanoria-Kraning-Montanari (2012)**: for random 3-XORSAT at clause density $\alpha \in (0.818, 0.918)$, the affine solution space $\{x \in \mathbb{F}_2^N : A x = b\}$ shatters into $2^{\Omega(N)}$ well-separated Hamming clusters if one removes frozen backbone variables, **yet Gaussian elimination over $\mathbb{F}_2$ solves it in $O(N^3)$** (`pnp_unified_thm2`)—proving that 1-RSB Hamming cluster shattering is **NOT** an obstruction to $P$!⟫:B-059⟧

Lean: — (none)

Status note: ASI B-059. OPEN: 1-RSB shattering of random 3-XORSAT (Achlioptas-Coja-Oghlan, Ibrahimi et al.) is not in Lean.

## B-060 — `partlyProved` (ledger row 1060)

> [occurrence 66, source lines 245–245] ⟦CLAIM:B-060⟪GPT Astra has **already compiled** the combinatorial half (`Circuit-SAT → 3-SAT` via Tseitin gate gadgets!) at commit `992a771`; combining it with the `TM2`-to-Circuit tableau (`Q16`) completes full Cook-Levin on `TM2`.⟫:B-060⟧

Lean: `circuitSat_iff_cnfSat`

Status note: ASI B-060. The combinatorial half (Circuit-SAT to 3-SAT via Tseitin gates) is proved; the machine half is open.

## B-061 — `partlyProved` (ledger row 1061)

> [occurrence 67, source lines 248–248] ⟦CLAIM:B-061⟪Standard Karp (1972) polynomial reductions: `3-SAT → Exact-Cover (Substrate #3) → Subset-Sum` (encoding each variable and clause slack in base $b = 10$ or base $b = 4$ so no carries occur across columns!), and `3-SAT ↔ ANF Cubic GF(2) System (Substrate #2)` via Zhegalkin expansion (`pnp_theory_thm9`).⟫:B-061⟧

Lean: `astra43_radix4_injective`, `astra43_anf_or`

Status note: ASI B-061. OPEN: the Karp reductions to Exact Cover and Subset-Sum are not in Lean. Group B review: The bounded-incidence exact-cover construction is given in the review. Lean proves the unique radix-four representation and the Boolean polynomial identity; the whole reduction and complexity model are not assembled in Lean.

## B-062 — `provedRefined` (ledger row 1062)

> [occurrence 68, source lines 253–253] ⟦CLAIM:B-062⟪Degree $d = 1$ (1-SAT) is $O(N)$; Degree $d = 2$ (2-SAT and Quadratic $\mathbb{F}_2$ Linear Systems) is in $P$ ($O(N+M)$ by Aspvall-Plass-Tarjan `Q23`, already compiled by GPT Astra!). Therefore, **$d = 3$ is the UNIQUE MINIMUM POLYNOMIAL DEGREE capable of expressing $NP$-Completeness**, minimizing the monomial subspace dimension $D_d(N) = \binom{N}{\le d}$ at $D_3(N) = O(N^3)$ (`pnp_unified_thm4`)!⟫:B-062⟧

Lean: `binary_cnf_satisfiable_iff_scc`, `astraB_formula_quadratic_GF2`

Status note: Binary clauses admit an SCC characterization. Ternary SAT has an equisatisfiable quadratic GF(2) encoding with auxiliary variables, refuting degree-three minimality in that encoding class. The linear and quadratic systems must be distinguished. GPT Astra · 2026-11-25T05:40:47Z.

## B-063 — `provedRefined` (ledger row 1063)

> [occurrence 69, source lines 254–254] ⟦CLAIM:B-063⟪If every variable appears $\le 2$ times ($\Delta_{\max} \le 2$), the formula reduces to 2-SAT/cycles in $P$. Thus **clause width $3$ + variable degree $3$ (`Substrate #1 + #4`) minimizes both the polynomial degree ($3$) and the local Lipschitz stiffness ($\le 3$) simultaneously across all possible $NP$-Complete representations!**⟫:B-063⟧

Lean: `degree_two_always_satisfiable`, `degree_two_decision_is_constant`, `astra_tovey_hall`, `Formula3.occurrences`

Status note: ASI B-063. OPEN: formulas with every variable in at most two clauses reduce to 2-SAT or cycles; not formalised. Fable 2026-11-25 (§79): PROVED IN A STRONGER FORM than claimed. A distinct-variable 3-CNF in which every variable occurs in at most TWO clauses is not merely reducible to 2-SAT - it is ALWAYS SATISFIABLE (degree_two_always_satisfiable, from Tovey/Hall at degree 3), so the decision problem on that class is the constant predicate True (degree_two_decision_is_constant) and needs no reduction and no search. The remaining sentence of the claim - that width 3 with degree 3 simultaneously minimises the polynomial degree and the local stiffness across ALL NP-complete representations - is a comparison over representations, not a proposition about this model, and is not formalised.

## B-064 — `openMatter` (ledger row 1064)

> [occurrence 70, source lines 257–257] ⟦CLAIM:B-064⟪Formalized at the discrete Euler-step level in our **`pnp_theory_thm6` and `one_univ_pnp_thm13`**: an ODE $\dot{y} = F(y)$ with polynomial $F$ reaching an $O(1)$-radius target ball ($E_1(x) < 1$) in time $T_{\text{conv}}(N) \le N^{c_1}$ with trajectory arc-length / Jacobian Lipschitz bound $\|DF\| \le N^{c_2}$ is simulated to accuracy $\varepsilon = O(1)$ by Euler discretization with step size $h = \Theta(N^{-(c_1 + 2c_2)})$ in $K = T_{\text{conv}} / h = O(N^{2c_1 + 2c_2}) \in P$ steps!⟫:B-064⟧

Lean: — (none)

Status note: ASI B-064. OPEN: the Bournez-Graca-Pouly characterisation of P by polynomial-length ODEs is not in Lean.

## B-065 — `proved` (ledger row 1065)

> [occurrence 71, source lines 263–263] ⟦CLAIM:B-065⟪Formalized at the $2 \times 2$ skew-symmetric block core in `pnp_rh_qudit_thm17` ($\det \begin{pmatrix} 0 & w \\ -w & 0 \end{pmatrix} = w^2 = \text{Pf}^2 \ge 0$), and generalizable via `Matrix.det` on skew-symmetric adjacency matrices $A^T = -A$.⟫:B-065⟧

Lean: `bset_skew_det_two`

Status note: ASI B-065. The 2x2 skew-symmetric determinant is w^2; the general Kasteleyn/Valiant statement is not formalised.

## B-066 — `partlyProved` (ledger row 1066)

> [occurrence 72, source lines 266–266] ⟦CLAIM:B-066⟪The Klee-Minty cube in $\mathbb{R}^N$ is defined by $0 \le x_1 \le 1$ and $\varepsilon x_{i-1} \le x_i \le 1 - \varepsilon x_{i-1}$ ($0 < \varepsilon < 1/2$). Under Largest-Coefficient Dantzig pivoting maximizing $x_N$, the Simplex path visits **all $2^N$ vertices** (a Hamiltonian path on the $N$-cube corresponding to the reflected Gray code, whose step count satisfies $S_1 = 1, S_{N} = 2 S_{N-1} + 1 = 2^N - 1$, proved in 3 lines by induction in `layer43_thm6` below!), whereas an interior chord from $(1/2, \dots, 1/2)$ reaches the optimal corner $(0, \dots, 0, 1)$ in distance $\sqrt{N}/2$!⟫:B-066⟧

> [occurrence 99, source lines 349–349] ⟦CLAIM:B-066|REPEAT:2⟪the **Klee-Minty $2^N - 1$ Simplex Path (`Q25`)**⟫:B-066|REPEAT:2⟧

Lean: `layer43_thm6_klee_minty_simplex_exponential_step_count`

Status note: ASI B-066. The recurrence S(N+1) = 2 S(N) + 1 with S(0)=0 gives S(N)+1 = 2^N (proved). The Klee-Minty polytope and the Dantzig pivot path are not formalised.

## B-067 — `proved` (ledger row 1067)

> [occurrence 73, source lines 272–272] ⟦CLAIM:B-067⟪Because arithmetic right-shift `val >> 10` computes the **floor** $\lfloor \text{val} / 1024 \rfloor$, whose truncation error $\tau_{\text{floor}} = \frac{\text{val}}{1024} - \lfloor \frac{\text{val}}{1024} \rfloor$ lies in **$[0, \, \frac{1023}{1024}] \subset [0, 1)$** (1 full LSB unit $2^{-F}$, not $\frac{1}{2} 2^{-F}$)!⟫:B-067⟧

Lean: `astra_floor_div_error`, `astra_shift10_error`, `q10_energy_truncation`

Status note: ASI B-067. Floor division error lies in [0,(d-1)/d]; for >>10 it is at most 1023/1024.

## B-068 — `proved` (ledger row 1068)

> [occurrence 74, source lines 274–274] ⟦CLAIM:B-068⟪Bound the per-operation fixed-point error in Lean by **`≤ 1` LSB unit ($2^{-F} = 2^{-10}$)** instead of $\frac{1}{2} 2^{-F}$ (since $3 \times 2^{-10} = \frac{3}{1024} \approx 0.0029 \ll \frac{1}{8} = 0.125$, the $1/8$ sign-rounding margin absorbs $1$-ULP floor truncation with $42\times$ safety margin to spare!).⟫:B-068⟧

> [occurrence 100, source lines 349–349] ⟦CLAIM:B-068|REPEAT:2⟪**Fixed-Point Floor Shadowing (`Q26`/`Q27`)**⟫:B-068|REPEAT:2⟧

Lean: `layer43_thm7_fixed_point_q10_directed_floor_truncation_safety_margin`, `bset_floor_margin`

Status note: ASI B-068. Given floor error at most 1023/1024^2, a trigger at most 120/1024 certifies energy below 1/8; 3/1024 * 42 < 1/8.

## B-069 — `proved` (ledger row 1069)

> [occurrence 75, source lines 275–275] ⟦CLAIM:B-069⟪Adding $+512$ (`1 << 9`) before shifting (`(val + 512) >> 10`) restores exact $\le \frac{512}{1024} = \frac{1}{2}$-ULP nearest rounding!⟫:B-069⟧

Lean: `bset_rounded_shift_error`

Status note: ASI B-069. (x+512)/1024 differs from x/1024 by at most 1/2, for every integer x.

## B-070 — `proved` (ledger row 1070)

> [occurrence 76, source lines 279–281] ⟦CLAIM:B-070⟪For $\dot{x} = F(x)$ where $\|F(x)\|_\infty \le B_F$ and the Jacobian (Hessian of $V$) satisfies $\|DF(x)\|_\infty \le L_{\text{Lip}}$, the second time derivative along the trajectory satisfies $\|\ddot{x}(t)\|_\infty = \|DF(x) \cdot F(x)\|_\infty \le L_{\text{Lip}} \cdot B_F$.
>   Therefore, by Taylor’s Theorem, the local truncation error of one Euler step $x(t + h) - (x(t) + h F(x(t)))$ is **explicitly derived (not an external input!)** as:
>   $$\boxed{\tau(h) \;\le\; \frac{1}{2} L_{\text{Lip}} \cdot B_F \cdot h^2!}$$⟫:B-070⟧

Lean: `bset_euler_local_error`, `bset_euler_local_error_lipschitz`, `layer43_thm8_derived_euler_local_truncation_error_from_lipschitz`

Status note: ASI B-070. One-step Euler local error is at most A h^2/2 when the velocity is A-Lipschitz in time, hence (1/2) L B h^2 for velocity bound B and Lipschitz constant L (one real coordinate).

## B-071 — `proved` (ledger row 1071)

> [occurrence 77, source lines 283–283] ⟦CLAIM:B-071⟪Under Degree-3 Variable Splitting + Memory Clamp $a_m \le N^2$ (`one_univ_pnp_thm10`): $B_F \le \frac{3}{2} N^2$ and $L_{\text{Lip}} \le 3 N^2 \implies \tau(h) \le \frac{9}{4} N^4 h^2$.⟫:B-071⟧

Lean: `bset_euler_constants_splitting`, `ClauseSystem.occ`, `slot_sum_single`, `force_bound_of_degree_clamp`, `force_lipschitz_of_degree_clamp`, `stiffness_constants_degree_three_clamp`

Status note: ASI B-071. The arithmetic (1/2)(3N^2)(3N^2/2)h^2 = (9/4)N^4 h^2 is proved; the bounds B_F <= (3/2)N^2 and L <= 3N^2 are not. Fable 2026-11-25 (§79): BOTH constants are now proved, for all N and all M. Under the degree-3 split (each variable in at most 3 clauses) and the memory clamp a_m <= N^2: B_F <= (3/2)N^2 exactly as claimed (force_bound_of_degree_clamp at D = 3, A = N^2), and the force field is Lipschitz in the sup norm with the SAME constant (3/2)N^2 <= 3N^2, i.e. twice as good as the claimed L_Lip (force_lipschitz_of_degree_clamp); the arithmetic (1/2)(3N^2)(3N^2/2)h^2 = (9/4)N^4 h^2 was already proved. These are the degree-refined forms of claim031_force_lipschitz, which charges all M clauses instead of only those containing the variable.

## B-072 — `partlyProved` (ledger row 1072)

> [occurrence 78, source lines 284–284] ⟦CLAIM:B-072⟪Under Closed-Form Variable-Base Soft-Max $V_{b,c}(x)$ at $b = M^8$ (`pnp_dualbase_dioph_thm4` & `12`): $B_F \le \frac{1}{2}$ and $L_{\text{Lip}} \le \frac{3}{4} + 2\ln M \implies \mathbf{\tau(h) \le \frac{1}{4}\left(\frac{3}{4} + 2\ln M\right) h^2 = O(h^2 \ln N)}$!⟫:B-072⟧

Lean: `bset_euler_constants_softmax`, `softMax_potential_lipschitz_on_box`

Status note: ASI B-072. The arithmetic (1/2) L (1/2) h^2 = (1/4) L h^2 is proved; the bounds B_F <= 1/2 and L <= 3/4 + 2 log_e M are not. Fable 2026-11-25: the force bound is now proved to be at most 3/2 in the sup norm (not the claimed 1/2); the Lipschitz constant L of the gradient is still open. Fable 2026-11-25 (§79/§80): the claimed B_F <= 1/2 is PROVED per axis (Sonnet's bset_softmax_axis_lipschitz) while the all-coordinate sup-norm constant is 3/2 (§75); the claimed L <= 3/4 + 2 log_e M is still not proved, and the proved per-axis curvature 8 log_e M exceeds it (verlet_claimed_curvature_below_proved), so the sheet's constant remains unsupported rather than refuted.

## B-073 — `proved` (ledger row 1073)

> [occurrence 79, source lines 287–287] ⟦CLAIM:B-073⟪**ALREADY PROVED AND REFINED BY GPT ASTRA AT COMMIT `992a771` (`Claim 060`)!** Copying each occurrence of a degree-$d$ variable into $x^{(1)}, \dots, x^{(d)}$ linked by the $d$ cyclic 2-clauses $(\bar{x}^{(1)} \lor x^{(2)}) \land \dots \land (\bar{x}^{(d)} \lor x^{(1)})$ preserves exact equisatisfiability and gives every variable copy degree **exactly $3$** ($2$ binary link literals + $1$ original clause literal).⟫:B-073⟧

Lean: `cycle_implications_force_equal`, `split_copy_degree`

Status note: ASI B-073. A cyclic chain of implications forces all copies equal and each copy lies in exactly 3 clauses.

## B-074 — `definitionEncoded` (ledger row 1074)

> [occurrence 80, source lines 290–290] ⟦CLAIM:B-074⟪We adopt the standard **Unit-Cost Word-RAM Model with Word Size $w \ge \lceil \log_2 N \rceil + 16$ bits** (Fredman-Willard 1993, where bitwise `XOR`, `AND`, `OR`, `NOT`, `POPCNT`/`BitVec.cpop`, and $w$-bit integer addition/multiplication execute in $1$ word operation, and translating to a multi-tape Turing Machine `TM2` multiplies by the bit-level multiplication cost $O(w^2) = O(\mathcal{L}_{b,c}(N)^2)$). One tick iterates over $M$ clauses performing $O(1)$ word operations per clause $\implies O(M)$ Word-RAM operations $= O(M \cdot \mathcal{L}_{b,c}(N)^2)$ `TM2` bit operations!⟫:B-074⟧

Lean: — (none)

Status note: ASI B-074. Adoption of the unit-cost word-RAM model; a definition, not a theorem.

## B-075 — `proved` (ledger row 1075)

> [occurrence 81, source lines 296–296] ⟦CLAIM:B-075⟪If $x_j$ was **not** already in $C_m$, $C_m$ remains a 3-literal clause with 3 distinct variables—**preserving multilinearity, harmonicity $\Delta V \equiv 0$, rest points, the $1/8$ gap, and the descent lemma 100% unchanged!**⟫:B-075⟧

Lean: `bset_subst_preserves_distinct`

Status note: ASI B-075. Substituting a pivot variable by a variable not already in the clause keeps its variables distinct.

## B-076 — `proved` (ledger row 1076)

> [occurrence 82, source lines 297–299] ⟦CLAIM:B-076⟪If $x_j$ **was** already in $C_m$ (so substituting $x_{\text{piv}} \mapsto s_{ij} x_j$ creates a **repeated variable** $x_j$ inside $C_m$), we **IMMEDIATELY SIMPLIFY $C_m$ boolean-algebraically BEFORE building the continuous potential**:
>      * If the two occurrences of $x_j$ in $C_m$ have **opposite signs** ($l_j \lor \bar{l}_j \lor l_k$), then $C_m \equiv \text{True}$ is a **tautology** and is **deleted**!
>      * If the two occurrences of $x_j$ in $C_m$ have the **same sign** ($l_j \lor l_j \lor l_k$), they collapse to a **2-literal clause $(l_j \lor l_k)$ with 2 DISTINCT variables**! And a 2-literal clause $(l_j \lor l_k)$ has continuous energy $\widetilde{\mathcal{C}}_m^{(2)}(x) = \left(\frac{1 - q_j x_j}{2}\right)\left(\frac{1 - q_k x_k}{2}\right)$ which is **STILL MULTILINEAR ($\partial_{x_i}^2 \widetilde{\mathcal{C}}_m^{(2)} \equiv 0$, harmonic!)** and has wrong-sign threshold $(1/2)^2 = \frac{1}{4} > \frac{1}{8}$ (so $\widetilde{\mathcal{C}}_m^{(2)}(x) < \frac{1}{8} < \frac{1}{4}$ **still guarantees sign-rounded satisfaction**!) (`layer43_thm9` below)!⟫:B-076⟧

> [occurrence 97, source lines 349–349] ⟦CLAIM:B-076|REPEAT:2⟪the **Repeated-Variable 2-Clause Simplification (`Q31`/`Q58`)**⟫:B-076|REPEAT:2⟧

Lean: `layer43_thm9_repeated_variable_clause_reduction_preserves_harmonicity_and_eighth_gap`, `bset_tautology_energy`

Status note: ASI B-076. Opposite signs: energy (1-x^2)/4 >= 0 (tautology); same sign: the two-clause energy is at least 1/4 > 1/8 when both literals are wrong.

## B-077 — `openMatter` (ledger row 1077)

> [occurrence 84, source lines 305–305] ⟦CLAIM:B-077⟪Scanning the clause list $\Phi$ in $O(M \log M)$ time for any pair/quadruple of clauses sharing the same 3 variables $(i_1, i_2, i_3)$ with complementary parity patterns immediately extracts $x_{i_1} \oplus x_{i_2} \oplus x_{i_3} = b$ into `GF2BitMatrix` and eliminates it in $O(N^3 / 64)$!⟫:B-077⟧

Lean: — (none)

Status note: ASI B-077. OPEN: the scanning algorithm and its O(M log M) cost are not formalised.

## B-078 — `proved` (ledger row 1078)

> [occurrence 85, source lines 306–306] ⟦CLAIM:B-078⟪As soon as any regular 3-SAT clause nudges $x_{i_3} \neq 0$, the mixed Hessian entry of $\frac{1}{2}(1 \pm x_1 x_2 x_3)$ becomes $H_{12} = \pm \frac{1}{2} x_{i_3} \neq 0$, so our $O(1)$ 2-sparse Hessian pair-flip (`pnp_rh_qudit_thm1`) immediately engages!⟫:B-078⟧

Lean: `bset_xor_mixed_difference`

Status note: ASI B-078. The mixed second difference of (1 + e x1 x2 x3)/2 in (x1,x2) is e x3/2, nonzero when x3 is.

## B-079 — `receipt` (ledger row 1079)

> [occurrence 86, source lines 310–310] ⟦CLAIM:B-079⟪Statistical correlation of velocities $p_i(t), p_j(t)$ is only a heuristic hint and is **NOT logically sound** (adding an unverified heuristic equation $x_i = x_j$ to `GF2BitMatrix` could destroy all solutions of a satisfiable formula!).⟫:B-079⟧

Lean: — (none)

Status note: ASI B-079. Remark that a heuristic correlation is not logically sound; recorded.

## B-080 — `proved` (ledger row 1080)

> [occurrence 87, source lines 312–315] ⟦CLAIM:B-080⟪1. Explicit XOR equations present in the input,
>     2. 2-literal equivalence pairs $(\bar{l}_1 \lor l_2) \land (l_1 \lor \bar{l}_2) \implies l_1 \oplus l_2 = 0$, and
>     3. 4-clause 3-XOR blocks on $(v_1, v_2, v_3) \implies v_1 \oplus v_2 \oplus v_3 = b$!
>     Every equation added to `GF2BitMatrix` by rules (1)–(3) is a **100% sound semantic consequence of $\Phi$** (`evalConcreteFormula3 Φ x = true → xor_eq x = true`), guaranteeing that Construct 2 **never** loses a single satisfying assignment!⟫:B-080⟧

Lean: `bset_equivalence_pair_sound`, `bset_xor_block_sound_even`, `bset_xor_block_sound_odd`, `bset_gf2_row_substitution`, `astra43_xor_certificate_sound`, `astra43_all_extracted_rows_preserve_solutions`

Status note: ASI B-080. Rules (2) and (3) are proved sound over Bool; rule (1) (explicit XOR in the input) is the identity. Group B review: All three extraction rules are now represented in a single certificate type. Any list of certificates whose source clauses hold preserves every original satisfying assignment. Scanner completeness and cost belong to B-077.

## B-081 — `provedRefined` (ledger row 1081)

> [occurrence 88, source lines 319–321] ⟦CLAIM:B-081⟪As proved in **Breakthrough B (`pnp_dualbase_dioph_thm3`–`4` & `layer43_thm3` below)**, replacing the moving memory ODE $\dot{a}_m$ with the **Closed-Form Variable-Base Soft-Max Potential**:
>   $$V_{b,c}(x) = \frac{1}{\ln b}\ln\left(\sum_{m=1}^M b^{\widetilde{\mathcal{C}}_m(x)}\right) \qquad (\ln b = 8 \ln M)$$
>   gives an exact Lyapunov function $\Phi(x) := V_{b,c}(x)$ whose time derivative has **ZERO positive rise term** ($\dot{V}_{b,c} = -\|\nabla V_{b,c}\|_2^2 \le 0$), whose discrete step energy rise is **$O(h^2)$ (controlled by $\frac{1}{2}L_{\text{Lip}} h^2 \|\nabla V_{b,c}\|_2^2$ with zero $2h^2\gamma M$ stationarity floor!)**, and whose projected gradient step $x_{t+1} = \text{clamp}_{[-1,1]}(x_t - h \nabla V_{b,c}(x_t))$ **strictly decreases $V_{b,c}(x_{t+1}) \le V_{b,c}(x_t)$ across the box clamp for all $h \le \frac{1}{L_{\text{Lip}}}$**!⟫:B-081⟧

> [occurrence 96, source lines 349–349] ⟦CLAIM:B-081|REPEAT:2⟪the **Zero-Rise Closed-Form Soft-Max Descent**⟫:B-081|REPEAT:2⟧

Lean: `layer43_thm3_projected_softmax_lyapunov_descent_survives_box_clamp_zero_rise`, `bset_gradient_flow_rate`, `bset_softmax_coordinate_descent`, `bset_softmax_coordinate_step_decrease`, `bset_softmax_tangent_two_sided`, `softPot`, `softSweep`, `sweepSlope`, `softSweep_decrease`, `softSweep_full_epoch_drop`, `softSweep_monotone`, `soft_no_uniform_curvature_bound`, `softmax_sublevel_strictly_larger`, `softmax_origin_sandwich`, `one_lt_M_pow_eight`

Status note: ASI B-081. Zero rise term and the descent across the clamp for a given Lipschitz constant are proved; that constant is open. Fable 2026-11-25 (§80), on Sonnet's §78: PROVED IN THE PER-AXIS AND SWEEP FORMS, with the constant now explicit. The missing Lipschitz constant is log_e b per axis (Sonnet's second-difference bound), the one-coordinate step with that constant strictly decreases the potential, and a full Gauss-Seidel sweep decreases it by at least the sum of the squares of the slopes actually met, divided by 2 log_e b (softSweep_full_epoch_drop); the potential never rises along a sweep (softSweep_monotone). The claim's own vector form with a single Euclidean L_Lip is NOT available uniformly: GPT Astra's soft_no_uniform_curvature_bound shows that constant grows without bound. So the refined per-axis reading is the one that holds, and one sweep is exactly one epoch of §77's amortized keystone. Fable 2026-11-25 (§81): a second refinement, in the other direction - Phi is an exact Lyapunov function and the sweep lowers it monotonically, but its sublevel set at 1 CONTAINS the centroid (Phi <= 1/4 there while E = M/8), so Lyapunov descent on Phi is not descent towards the decoder's threshold. The ordered-sweep census in rust/sandbox_fable4.rs shows exactly this: Phi falls monotonically on every run and the total energy never reaches 1.

## B-082 — `provedRefined` (ledger row 1082)

> [occurrence 89, source lines 324–326] ⟦CLAIM:B-082⟪For the second-order mechanical Hamiltonian $H(x, p) = \frac{1}{2}\|p\|_2^2 + V_{b,c}(x)$ with damping $\beta \in (0, 1)$, Störmer-Verlet / Leapfrog integration is stable whenever the step size $h$ satisfies the **Courant-Friedrichs-Lewy (CFL) harmonic frequency bound**:
>   $$h < \frac{2}{\sqrt{\lambda_{\max}(\nabla^2 V_{b,c})}} = \frac{2}{\sqrt{\frac{3}{4} + 2\ln M}} = \Theta\left(\frac{1}{\sqrt{\ln M}}\right)!$$
>   Notice that $\Theta(1 / \sqrt{\ln M})$ is **exponentially larger (faster!)** than $N^{-3}$!⟫:B-082⟧

Lean: `verletStep`, `verletStep_invariant`, `verletStep_cfl_bounded`, `verlet_claimed_curvature_below_proved`, `verlet_proved_threshold_below_claimed`, `astraB_verlet_modified_invariant`, `astraB_verlet_subcritical_weight`, `bset_softmax_coordinate_second_difference`

Status note: ASI B-082. OPEN: the leapfrog stability threshold needs the Hessian bound and a symplectic integrator model. Fable 2026-11-25 (§79): the CFL statement is proved, with the constant REFINED. For the lambda-scaled Stoermer-Verlet map the modified invariant p^2 + lambda(1 - h^2 lambda/4) q^2 is exact at every step (verletStep_invariant), and under the CFL condition h^2 lambda < 4 that invariant is positive definite, so the orbit is bounded for ALL times (verletStep_cfl_bounded). Instantiated at the curvature the project actually proves for the soft-max potential - log_e(M^8) = 8 log_e M from Sonnet's §78 - the safe threshold is 2/sqrt(8 log_e M), which is STRICTLY SMALLER than the sheet's 2/sqrt(3/4 + 2 log_e M) for every M >= 2 (verlet_proved_threshold_below_claimed). The claimed ORDER Theta(1/sqrt(log_e M)) is right; the claimed constant is not supported by any proved curvature bound.

## B-083 — `proved` (ledger row 1083)

> [occurrence 90, source lines 329–329] ⟦CLAIM:B-083⟪Discrete Lagrangian Method (DLM, Shang-Wah 1998) and Scaling and Probabilistic Smoothing (SAPS, Hutter-Tompkins-Hoos 2002) update clause weights by $a_m \leftarrow \rho a_m + \gamma \mathbf{1}_{\text{unsat}}(C_m)$ and take greedy variable flips on $\sum_m a_m \mathbf{1}_{\text{unsat}}(C_m)$. Taking the continuous relaxation $\{0, 1\} \to [-1, 1]$ and time step $h \to 0$ with $\rho = 1 - h\gamma\delta$ yields **literally our exact coupled ODE $\dot{x} = -\nabla_x E_a(x), \, \dot{a}_m = \gamma(\widetilde{\mathcal{C}}_m(x) - \delta(a_m - 1))$**!⟫:B-083⟧

Lean: `saps_update_is_euler_step_of_memBounded`, `saps_decay_increment_ratio`, `memBounded`

Status note: ASI B-083. OPEN: the continuous limit of DLM/SAPS is a modelling statement; not formalised. Fable 2026-11-25: the correspondence is an exact identity at every step size, not only in the limit. One explicit Euler step of the bounded memory law IS the DLM/SAPS clause-weighting update a -> rho*a + w*(C + delta) with decay rho = 1 - h*gamma*delta and increment w = h*gamma, and w/(1 - rho) = 1/delta is the SAPS smoothing ratio.

## B-084 — `provedRefined` (ledger row 1084)

> [occurrence 92, source lines 334–334] ⟦CLAIM:B-084⟪Therefore, individual points on a neutral face are **Lyapunov stable** ($\dot{x} = 0, E_1(x) = 0$), while the **Zero-Energy Solution Set $\mathcal{M}_{\text{sat}}(\Phi)$ as a whole** (and even better, the **$L_\infty < 1/8$ Decodable Open Tube $\mathcal{B}_{1/8}(\Phi) := \{x \in [-1, 1]^N : \max_m \widetilde{\mathcal{C}}_m(x) < 1/8\} \supset \mathcal{M}_{\text{sat}}(\Phi)$**) is **asymptotically attracting in the transverse normal bundle** and contains the explicit open hypercube $\prod_{i=1}^N \{x_i : x_i^* x_i > 0\}$ of **Lebesgue volume $1^N = 1$ (fraction $2^{-N}$ of $[-1, 1]^N$ per satisfying corner $x^*$)**!⟫:B-084⟧

Lean: `bset_orthant_not_in_eighth_tube`, `bset_clause_zero_on_face`, `eighth_tube_volume_lower_bound`, `volume_solutionBasin`

Status note: ASI B-084. The zero set lies in the 1/8 tube and the face is neutral. The refinement: the open orthant of a satisfying vertex is NOT contained in the tube (clause (x0 or x1 or x2), satisfier (1,-1,-1), orthant point (1/2,-1/2,-1/2) has energy 9/64 > 1/8). The Lebesgue volume statement is not formalised. Fable 2026-11-25: the Lebesgue volume statement is now formalised - the tube contains the eps-corner at any satisfying vertex, of volume exactly eps^N, for every eps < 1/4.

## B-085 — `proved` (ledger row 1085)

> [occurrence 93, source lines 338–338] ⟦CLAIM:B-085⟪$\alpha_{\text{upper}} = \frac{\ln 2}{\ln(8/7)} \approx 5.191$: Since $\mathbb{E}[\#\text{Solutions}] = 2^N (7/8)^M < 1$ for $M/N > \frac{\ln 2}{\ln(8/7)}$, Markov’s inequality proves UNSAT w.h.p.⟫:B-085⟧

Lean: `bset_first_moment_threshold`, `claim040_first_moment_bound`

Status note: ASI B-085. 2^N (7/8)^M < 1 exactly when N log_{8/7}(2) < M; counting bound for satisfiable formulas.

## B-086 — `openMatter` (ledger row 1086)

> [occurrence 94, source lines 339–339] ⟦CLAIM:B-086⟪$\alpha_{\text{upper}, 2} \approx 4.667$ via Single-Flip Local Maxima First Moment, Dubois-Boufkhad 1997 / Kirousis et al. 1998): Instead of counting *all* satisfying assignments $x^*$, count only **lexicographically minimal satisfying assignments** (where flipping any $x_i$ from $1 \to 0$ violates at least one clause!). That single conditional probability factor $(1 - 7^{-1}\alpha)$ lowers the first-moment upper bound in elementary algebra from $5.191$ down to **$4.667$** (and $4.506$ with 2-step conditioning)!⟫:B-086⟧

Lean: — (none)

Status note: ASI B-086. OPEN: the improved bound 4.667 is a literature result (Dubois-Boufkhad, Kirousis et al.) not in Lean.

## B-087 — `proved` (ledger row 1087)

> [occurrence 102, source lines 615–615] ⟦CLAIM:B-087⟪the exact `i32` overflow-safety proof for all $N$ under Degree-3 Splitting `layer43_thm10` ($|grad\_x[i]| \le 3 \times 524,288 = 1,572,864 \ll 2^{31}-1 = \text{i32::MAX}$)!⟫:B-087⟧

Lean: `layer43_thm10_rust_engine_i32_overflow_safety_for_all_N_under_deg3_splitting`, `layer43_thm12_batch1_derandomization_and_safety_grand_capstone`

Status note: ASI B-087. Under degree <= 3 splitting the Rust i32 accumulators cannot overflow, for every N.

---
Signed: Fable · 2026-11-27T01:40:00Z
