# ASI Answer Group B — B-claims B-088…B-140 (new) and repeats of B-001…B-087

Source: preserved/ASI_Answer_GroupB.md (verbatim); claim texts: ledger/claims_verbatim_B2.tsv (78 occurrences of 63 distinct ids).
New ids have `claimLedger` rows 1288…1340 (id = 1200 + B number). Repeated old ids keep their Group A rows (1000 + B number). Nothing is called false without a Lean proof.

Totals (new ids): definitionEncoded 4, openMatter 12, partlyProved 18, proved 19

Repeated Group A ids in this answer: B-001 (row 1001, x1), B-003 (row 1003, x2), B-013 (row 1013, x1), B-021 (row 1021, x2), B-042 (row 1042, x1), B-043 (row 1043, x1), B-050 (row 1050, x1), B-066 (row 1066, x1), B-081 (row 1081, x2), B-087 (row 1087, x1)

## B-088 — `proved` (ledger row 1288)

> [occurrence 1, source lines 9–10] ⟦CLAIM:B-088⟪At the origin $x = (0, 0, \dots, 0)$, every 3-SAT clause has energy $\widetilde{\mathcal{C}}_m(0) = (\frac{1}{2})^3 = \frac{1}{8}$, so total energy at the origin is **$E_1(0) = \frac{M}{8}$**.
>     — If you run our **Sequential Conditional-Expectation Bit-Rounder (`layer43_thm1`–`2`)** starting *immediately* at the origin $x = 0$ (with zero flow ticks!), it deterministically finds a Boolean assignment $s_{\text{greedy}} \in \{-1, +1\}^N$ violating at most $\lfloor E_1(0) \rfloor = \lfloor M / 8 \rfloor$ clauses (satisfying $\ge \frac{7}{8}M$ clauses—**Johnson’s 1974 / Karloff-Zwick $7/8$ bound!**).⟫:B-088⟧

> [occurrence 10, source lines 55–55] ⟦CLAIM:B-088|REPEAT:2⟪At the origin $x = (0, 0, \dots, 0)$, our multilinear energy is $E_1(0) = \sum_{m=1}^M \widetilde{\mathcal{C}}_m(0) = \frac{M}{8}$ (meaning $\frac{7}{8}M$ clauses are satisfied in expectation). Running our **Sequential Conditional-Expectation Pinning (`layer43_thm1`)** directly from $x = 0$ (at Tick $t = 0$, before running any ODE flow!) deterministically produces an assignment $s_{\text{ origin}} \in \{-1, +1\}^N$ violating $\le \frac{M}{8}$ clauses (**satisfying $\ge \frac{7}{8}M$ clauses in $O(NM)$ deterministic time**—formalized in `layer43_thm13` below!).⟫:B-088|REPEAT:2⟧

> [occurrence 32, source lines 160–160] ⟦CLAIM:B-088|REPEAT:3⟪At the centroid $x = (0, \dots, 0)$, $E_1(0) = \sum_{m=1}^M \frac{1}{8} = \frac{M}{8}$ violated clauses in expectation. By iterating our Sequential Conditional-Expectation Pinning (`layer43_thm1`), we deterministically obtain $s \in \{-1, +1\}^N$ with $E_1(s) \le \frac{M}{8}$ violated clauses, i.e., **at least $M - \frac{M}{8} = \frac{7}{8}M$ satisfied clauses**!⟫:B-088|REPEAT:3⟧

> [occurrence 69, source lines 348–348] ⟦CLAIM:B-088|REPEAT:4⟪Karloff-Zwick $7/8$ Achievability (`Q44`/`Q60`)⟫:B-088|REPEAT:4⟧

Lean: `layer43_thm13_karloff_zwick_seven_eighths_deterministic_achievability_from_centroid`, `maxsat_seven_eighths_vertex`, `maxsat_seven_eighths_formula`, `totalEnergy_origin`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-088. The origin energy is M/8 (totalEnergy_origin) and the method of conditional expectations from the origin gives a Boolean vertex with at least 7/8 of the clauses satisfied (maxsat_seven_eighths_vertex, all N, M, distinct variables). The ASI statement layer43_thm13 is the arithmetic M - v >= 7M/8 from v <= M/8.

## B-089 — `proved` (ledger row 1289)

> [occurrence 2, source lines 12–12] ⟦CLAIM:B-089⟪By `layer43_thm2`, it only needs to reduce $E_1(x(t))$ from $\frac{M}{8}$ down to **$< 1.0$** (a total energy drop of $\Delta E_1 = \frac{M}{8} - 1 < \frac{M}{8}$)!⟫:B-089⟧

Lean: `bset_decode_correct`, `bset_decoder_zero_violations`, `totalEnergy_origin`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-089. From any box point of energy below 1 the explicit decoder returns a Boolean vertex with zero violated clauses; the origin has energy M/8, so the drop needed is M/8 - 1 (arithmetic). That the flow achieves the drop is the Keystone matter, not claimed here.

## B-090 — `openMatter` (ledger row 1290)

> [occurrence 3, source lines 14–14] ⟦CLAIM:B-090⟪Because Håstad’s PCP reduction constructs **unsatisfiable** 3-XOR-SAT instances where the true minimum number of violated clauses is $\approx (\frac{1}{8} - \varepsilon)M$ (so no point in $[-1, 1]^N$ has $E_1(x) < 1$ on Håstad’s UNSAT instances!). On **SATISFIABLE** instances ($\min_{x \in [-1,1]^N} E_1(x) = 0$), Håstad’s theorem relies on **3-XOR parity gadgets**—which **Construct 2 (`GF2BitMatrix` + Affine Substitution `Q77`)** solves exactly in $O(N^3 / 64)$ time!⟫:B-090⟧

Lean: — (none)

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-090. Literature and modelling statement about Hastad's reduction (instances and parity gadgets) and about the GF(2) elimination removing them. No Lean statement of Hastad's theorem is available. Proved related facts: bset_or_clause_not_xor_definable (an OR clause is not an XOR system), the XOR-block energy identities of B-042.

## B-091 — `proved` (ledger row 1291)

> [occurrence 4, source lines 25–25] ⟦CLAIM:B-091⟪Every 3-SAT clause $(l_1 \lor l_2 \lor l_3)$ is the cubic Zhegalkin polynomial $1 \oplus (1 \oplus y_1)(1 \oplus y_2)(1 \oplus y_3) = 0 \in \mathbb{F}_2[y_1,\dots,y_N]/(y_i^2 - y_i)$ (`pnp_theory_thm9`). By **Schaefer’s Dichotomy Theorem (1978)**, no *invertible degree-1* affine change of variables $y \mapsto A y \oplus b$ on $\mathbb{F}_2^N$ can turn all cubic OR clauses into degree-1 XOR clauses simultaneously (because $|\text{Solutions of OR}| = 7$ is odd, while $|\text{Solutions of affine } \mathbb{F}_2\text{ subspace}| = 2^k$ is always a power of $2$!).⟫:B-091⟧

Lean: `bset_or_clause_not_xor_definable`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-091. Sonnet Section 83: the solution set of x0 or x1 or x2 is not closed under the ternary XOR of three solutions (a witness triple is given), whereas every solution set of XOR equations is closed under it; so no affine change of variables turns an OR clause into an XOR system. The count version (7 is not a power of two) is the same fact.

## B-092 — `proved` (ledger row 1292)

> [occurrence 5, source lines 27–30] ⟦CLAIM:B-092⟪Over $\mathbb{R}$, when you lift $x \in [-1, 1]^N$ into the **$D_3(N) = \frac{N^3 + 5N + 6}{6}$-dimensional degree-3 multilinear monomial basis**:
>      $$\mathcal{Y}(x) := \big(1, \;\; (x_i)_{1\le i\le N}, \;\; (x_i x_j)_{1\le i<j\le N}, \;\; (x_i x_j x_k)_{1\le i<j<k\le N}\big) \in [-1, 1]^{D_3(N)}$$
>      **EVERY 3-SAT clause $8\widetilde{\mathcal{C}}_m(x) = L_m(\mathcal{Y})$ becomes an EXACT DEGREE-1 LINEAR FUNCTIONAL of $\mathcal{Y}$ (`pnp_unified_thm5`)!**
>      In that $O(N^3)$-dimensional space $\mathbb{R}^{D_3(N)}$, all $M$ clauses form a polynomial-size Linear Program $L_m(\mathcal{Y}) \le 0$, and the entire nonlinear complexity of 3-SAT is compressed into the **Quadratic Segre Rank-1 Consistency Equations** $y_{ij} = y_i y_j$ and $y_{ijk} = y_{ij} y_k$ (`pnp_unified_thm8`)!⟫:B-092⟧

Lean: `bset_clause_monomial_expansion`, `bset_line_cubic`, `bset_cubic_coefficient_formula`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-092. Sonnet Section 83: 8 C_m = 1 - sum q x + sum q q x x - q q q x x x, an exact linear functional of the monomial lift 1, x_i, x_i x_j, x_i x_j x_k for every clause. The dimension (N^3 + 5N + 6)/6 is the earlier D3 closed form. The Segre consistency equations are definitions of the lift and are not separately claimed.

## B-093 — `openMatter` (ledger row 1293)

> [occurrence 8, source lines 40–40] ⟦CLAIM:B-093⟪Unlike unsatisfiable $PHP_N^{N-1}$, satisfiable $PHP_N^N$ is a **bipartite perfect matching problem**! Its linear-programming relaxation on $[0, 1]^{N^2}$ is the **Birkhoff Polytope of doubly stochastic matrices**, whose extreme points are **100% integral permutation matrices by the Birkhoff-von Neumann Theorem** (zero integrality gap, solved in $O(N^3)$)!⟫:B-093⟧

Lean: — (none)

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-093. Birkhoff-von Neumann integrality of the perfect-matching polytope for the satisfiable pigeonhole formula. Not formalised here.

## B-094 — `openMatter` (ledger row 1294)

> [occurrence 9, source lines 48–48] ⟦CLAIM:B-094⟪At most $D_3(N) = \frac{N^3 + 5N + 6}{6} = O(N^3)$ orthogonal saddle deflations ($c_{\text{defl}} = 3$), with per-step evaluation cost $O(M) = O(N)$ (or $O(N^3)$ for full Hessian/Gauss-Jordan update), giving a theoretical target exponent **$k \in [3, 6]$** ($T(N) \le C(N + M)^4$ for Path PNP-1/PNP-2, and $C(N + M)^6$ for Path PNP-3).⟫:B-094⟧

Lean: — (none)

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-094. Empirical exponents (1.35 to 1.85) and a target exponent in [3, 6] are speculative statements about the Keystone, not proved or refuted.

## B-095 — `openMatter` (ledger row 1295)

> [occurrence 11, source lines 56–56] ⟦CLAIM:B-095⟪Håstad’s theorem says that on general **UNSATISFIABLE** instances, achieving $\frac{7}{8} + \varepsilon$ is $NP$-hard.⟫:B-095⟧

Lean: — (none)

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-095. Hastad's 7/8 + eps inapproximability on general instances is a literature theorem; no Lean interface is proved in this file.

## B-096 — `proved` (ledger row 1296)

> [occurrence 12, source lines 59–61] ⟦CLAIM:B-096⟪Notice that Sequential Conditional-Expectation Pinning (`layer43_thm1`–`2`) is **monotone non-increasing from ANY starting point $x(T) \in [-1, 1]^N$**:
>        $$E_1(s^*) \;\le\; E_1\big(x(T)\big)!$$
>      * Therefore, you do **NOT** run conditional-expectation pinning at $x(0) = 0$! You first run the **Continuous Harmonic + 2-Sparse Hessian + `GF(2)` Flow** from $x(0) = 0$ up to tick $T$ until the continuous energy drops from $E_1(0) = \frac{M}{8}$ down to **$E_1(x(T)) < 1$**, and **THEN** run Sequential Conditional-Expectation Pinning on $x(T)$ to get $E_1(s^*) \le E_1(x(T)) < 1 \implies E_1(s^*) = 0$ (**$100\%$ satisfaction!**)!⟫:B-096⟧

Lean: `bset_decode_correct`, `bset_decoder_zero_violations`, `rounding_to_vertex`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-096. The decoder never increases the energy from any box start (E(s*) <= E(x)) and energy below 1 gives zero violations. That the flow reaches energy below 1 is the Keystone matter, not claimed in this row.

## B-097 — `partlyProved` (ledger row 1297)

> [occurrence 13, source lines 62–62] ⟦CLAIM:B-097⟪Conditional-expectation pinning itself **NEVER breaks** once $E_1(x(T)) < 1$ (`layer43_thm1`–`2` is an unconditional theorem for all multilinear functions!). The only place the pipeline can stall is if the continuous flow fails to reduce $E_1(x(t))$ from $\frac{M}{8}$ down to $< 1$ because all $N$ coordinates have $\nabla_{x_i} E_1 = 0$ and all $\binom{N}{2}$ pairs have $H_{ij} = 0$ simultaneously—which happens **only on pure 3-XOR cores at $x=0$** and is precisely what **Construct 2 (`GF2BitMatrix`)** eliminates!⟫:B-097⟧

Lean: `bset_decoder_zero_violations`, `force_at_origin_of_balanced`, `flowState_origin_stuck`, `xorGadget_zero_gradient_at_origin`, `bset_PL_fails_in_degree_two_class`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-097. Decoding never breaks below energy 1 (proved). The stall at the centroid is proved for every balanced system (force zero), and is not special to XOR cores; the sentence that it happens ONLY on pure 3-XOR cores is neither proved nor refuted (balancedF is a balanced formula; whether it contains an XOR core is not established).

## B-098 — `proved` (ledger row 1298)

> [occurrence 15, source lines 70–70] ⟦CLAIM:B-098⟪As proved in `Q9` (`layer43_thm4`), a satisfiable 3-SAT formula can have **$2^{cN} - 1$ strict local minima** on the discrete Boolean hypercube $\{-1, +1\}^N$ (where every 1-bit Hamming flip increases energy), whereas in the open continuous interior $(-1, 1)^N$, by $\Delta_x E_a(x) \equiv 0$, the number of strict interior local minima is **IDENTICALLY ZERO ($0$ vs. $2^{cN} - 1$!)**!⟫:B-098⟧

Lean: `layer43_thm4_disjoint_union_trap_multiplicity_and_parallel_escape_time`, `astra_energy_harmonic_coord`, `astra_energy_laplacian_zero`, `naive_flow_rest_vertex_iff_hamming_local_min`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-098. The disjoint union of k trap blocks has 2^k - 1 strict Hamming local minima on the cube (thm4, earlier sections); the interior energy is harmonic in every coordinate, so no interior point is a strict local minimum.

## B-099 — `definitionEncoded` (ledger row 1299)

> [occurrence 17, source lines 81–81] ⟦CLAIM:B-099⟪In the **64-Bit Word-RAM Model** (`Q30`), a 64-bit register `BitVec 64` executes bitwise `OR`, `AND`, `XOR`, `NOT` on all 64 bit-lanes in $1$ Word-RAM instruction (`BitVec.or`, `BitVec.and`, `BitVec.xor`), whereas a 1-bit scalar state machine executes $64$ separate 1-bit operations. GPT Astra has **already proved** the lane-exact majority equivalence for `Q69` at commit `992a771`; we formalize the Word-RAM instruction-count ratio `64 * k / 64 = k` in `projectC_thm7` / `one_univ_pnp_thm12`.⟫:B-099⟧

> [occurrence 42, source lines 238–238] ⟦CLAIM:B-099|REPEAT:2⟪Answered in `Q50` and formalized in `one_univ_pnp_thm12`: in a parameterized `WordRAM (w : ℕ)` cost model where each `BitVec w` bitwise operation (`&&&`, `|||`, `^^^`) has cost $1$, evaluating the 3-input majority `(a &&& b) ||| (b &&& c) ||| (a &&& c)` on $N$ words costs $5 N$ Word-RAM operations while producing $64 N$ scalar majority bits (ratio $64 : 1$).⟫:B-099|REPEAT:2⟧

Lean: `gf2_word_operation_count`, `packed_xor_one_word_op`, `swar_majority_lane`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-099. Word-RAM accounting: one 64-bit word operation acts on 64 lanes; encoded and proved in the earlier sections. The abstract count k = 64k/64 is arithmetic.

## B-100 — `definitionEncoded` (ledger row 1300)

> [occurrence 18, source lines 89–91] ⟦CLAIM:B-100⟪In standard complexity theory (Arora-Barak *Computational Complexity: A Modern Approach*, Theorem 2.1 / Sipser Theorem 7.20), the **Verifier Definition of $NP$**—
>   $$\mathcal{L} \in NP \iff \exists (V : \text{TM2}) (k, c : \mathbb{N}), \;\; x \in \mathcal{L} \iff \exists w \in \{0, 1\}^{\le |x|^k + k}, \;\; V(x, w) \text{ accepts in } \le (|x| + |w|)^c + c \text{ steps}$$
>   —is the **canonical modern definition of $NP$** (in fact, the official Clay Millennium Problem statement by Stephen Cook *literally uses the polynomial-time verifier relation definition* rather than nondeterministic transition tables!).⟫:B-100⟧

Lean: `InClassP`, `layer43_thm14_q51_np_verifier_witness_composition_polynomial_faithfulness`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-100. The verifier definition of NP. layer43_thm14 proves only the degree composition (n + len_w)^c <= 2^c n^(k c). Faithfulness to Mathlib's Turing.TM2 is a separate matter.

## B-101 — `partlyProved` (ledger row 1301)

> [occurrence 19, source lines 93–94] ⟦CLAIM:B-101⟪**(a) $\implies$ (b):** A nondeterministic TM running for $T(n) \le n^k + k$ steps makes at most $n^k + k$ binary nondeterministic branch choices; recording that sequence of branch choices as the witness string $w \in \{0, 1\}^{\le n^k + k}$ allows a deterministic `TM2` verifier $V(x, w)$ to simulate the deterministic path in $O(n^k)$ steps!
>   * **(b) $\implies$ (a):** A nondeterministic TM guesses the witness string $w \in \{0, 1\}^{\le n^k + k}$ in $|w| \le n^k + k$ steps and then runs the deterministic verifier $V(x, w)$ in $(n + |w|)^c \le O(n^{kc})$ steps!⟫:B-101⟧

> [occurrence 70, source lines 348–348] ⟦CLAIM:B-101|REPEAT:2⟪`TM2` Faithfulness & Decision-to-Search (`Q51`–`Q52`)⟫:B-101|REPEAT:2⟧

Lean: `layer43_thm14_q51_np_verifier_witness_composition_polynomial_faithfulness`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-101. The polynomial degree composition of witness length and verifier time is proved (thm14). The two machine simulations (nondeterministic acceptance to verifier and back) over Turing.TM2 are not formalised.

## B-102 — `partlyProved` (ledger row 1302)

> [occurrence 20, source lines 98–98] ⟦CLAIM:B-102⟪By combining `PequalsNP` (every $NP$ decision language is in $P$) with **`projectC_thm11` (`thm11_self_reduction_constructs_witness`)**: given any $NP$ relation $R(x, w)$ with $|w| \le |x|^k + k$, the prefix-extension language $L_{\text{prefix}} := \{ (x, w_{\text{pref}}) : \exists w_{\text{suff}}, \, R(x, w_{\text{pref}} \mathbin{++} w_{\text{suff}}) \}$ is itself in $NP$! Therefore, if `PequalsNP` holds, $L_{\text{prefix}} \in P$ is decidable in $O(|x|^{c_0})$ steps, and querying $L_{\text{prefix}}$ bit-by-bit for each of the $|w| \le |x|^k + k$ bits of the witness constructs the explicit valid witness $w^*$ in $(|x|^k + k) \cdot O(|x|^{c_0}) = O(|x|^{k + c_0})$ deterministic steps (`layer43_thm15` below)!⟫:B-102⟧

Lean: `thm11_self_reduction_constructs_witness`, `projectC_thm11_self_reducibility_decision_to_witness_construction`, `layer43_thm15_q52_decision_to_search_prefix_witness_construction`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-102. The call-count arithmetic len_w * T <= n^(k + c0) (thm15) and the earlier self-reducibility theorems are proved. The NP-membership of the prefix language over a machine model is not formalised.

## B-103 — `openMatter` (ledger row 1303)

> [occurrence 21, source lines 108–109] ⟦CLAIM:B-103⟪In the naive bound $L_{\text{Lip}} \le A \cdot D$, one assumes every clause incident to variable $x_i$ has its other two literal defects at their maximum value $d_2 = d_3 = 1$.
>   2. **However**, in the interior near $x \approx 0$, each literal defect is $d_k = \frac{1 - q_k x_k}{2} \approx \frac{1}{2}$, so the mixed derivative factor $\frac{1}{4} d_3$ in the Hessian $H_{ij} = \sum_m a_m \frac{q_i q_j}{4} d_3$ is **$\frac{1}{4} \cdot \frac{1}{2} = \frac{1}{8}$ (a factor of $8\times$ smaller than $1$!)**!⟫:B-103⟧

Lean: — (none)

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-103. A statement about the gap between the worst-case bound and the sandbox. No Lean proof of the 8-fold factor. Related proved bound: bset_clause_slope_bound (per-axis slope at most 1/2 on the box).

## B-104 — `proved` (ledger row 1304)

> [occurrence 22, source lines 110–110] ⟦CLAIM:B-104⟪**the box clamp `clamp(-1, 1)` absorbs all overshoot whenever a step pushes $x_i$ past a satisfying boundary $q_i x_i = +1$**: because $\widetilde{\mathcal{C}}_m(x)$ is **monotone decreasing** as $q_i x_i$ increases toward $+1$, ANY step $h$—no matter how large ($h = 128/D$ or $h = \infty$!)—that moves $x_i$ to the boundary $q_i x_i = +1$ and is clamped at $\pm 1$ **strictly decreases $\widetilde{\mathcal{C}}_m$ to $0$ without any quadratic Taylor overshoot** (`layer43_thm16` below)!⟫:B-104⟧

Lean: `layer43_thm16_q54_box_clamp_overshoot_at_satisfying_boundary_sets_energy_zero`, `bset_unit_step_spin`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-104. For the one clause C_m the clamped step to the satisfying wall gives defect zero hence C_m = 0 for any step size (thm16, and bset_unit_step_spin for the clamped iteration). No claim is made about the total energy, which can rise through other clauses.

## B-105 — `openMatter` (ledger row 1305)

> [occurrence 23, source lines 116–116] ⟦CLAIM:B-105⟪Notice first that $M^{-N}$ is the volume of the tiny hypercube *already inside* the decodable neighborhood at Tick $t = 0$ (before running the flow!). The measure premise of `FlowPolynomialConvergence` is the volume of the **Preimage Basin of Attraction $\Phi_T^{-1}(\mathcal{B}_{\text{decode}})$ after $T = \text{poly}(N)$ ticks of dissipative flow**! Because a dissipative flow ($\nabla \cdot \dot{x} < 0$ on the boundary/radial potential) **contracts phase-space volume onto the attractors** (so preimage volume grows backwards in time by $e^{|\nabla \cdot F| T}$!), a target basin of volume $2^{-N}$ can easily have a preimage basin of volume $\ge 1 - 2^{-N} > 1/2$!⟫:B-105⟧

Lean: — (none)

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-105. A phase-space volume argument; not formalised. Note the deterministic start removes the volume premise (B-021).

## B-106 — `proved` (ledger row 1306)

> [occurrence 25, source lines 123–125] ⟦CLAIM:B-106⟪In the damped memory ODE $\dot{a}_m = \gamma\big(\widetilde{\mathcal{C}}_m(x) - \delta(a_m - 1)\big)$, total memory $A_{\text{tot}}(t) := \sum_{m=1}^M a_m(t)$ satisfies the **Exact Linear Balance Identity**:
>   $$\frac{d}{dt} \sum_{m=1}^M a_m(t) = \gamma \left( E_1\big(x(t)\big) - \delta \sum_{m=1}^M \big(a_m(t) - 1\big) \right)$$
>   Thus $A_{\text{tot}}(t)$ is strictly increasing whenever $E_1(x(t)) > \delta(A_{\text{tot}}(t) - M)$, and relaxes downward when $E_1(x(t))$ drops near $0$.⟫:B-106⟧

Lean: `bset_total_memory_balance`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-106. Sonnet Section 83: the sum over clauses of the bounded memory law equals gamma (E - delta sum (a_m - 1)), for any number of clauses.

## B-107 — `proved` (ledger row 1307)

> [occurrence 26, source lines 127–127] ⟦CLAIM:B-107⟪Either set $\delta = 0$ (pure integral memory $\dot{a}_m = \gamma \widetilde{\mathcal{C}}_m(x) \ge 0$), where $\frac{d}{dt}\sum_m a_m(t) = \gamma E_1(x(t)) \ge \gamma \cdot 1 = \gamma > 0$ at every non-solution corner (making $\sum_m a_m(t)$ a **strictly monotone clock** until $E_1(x(t)) < 1$!)⟫:B-107⟧

Lean: `bset_total_memory_clock`, `bset_total_memory_balance`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-107. Sonnet Section 83: with delta = 0 the total memory increases at rate gamma E, at least gamma while E >= 1. The soft-max alternative is B-081.

## B-108 — `proved` (ledger row 1308)

> [occurrence 28, source lines 134–136] ⟦CLAIM:B-108⟪In `pnp_theory_thm8_energy_descent_telescoping_bounds_total_epochs`, the number of descent epochs $K$ to reach $E_1(x(K)) < 1$ from any starting state $x(0)$ is bounded by:
>   $$K \;\le\; \frac{E_1\big(x(0)\big) - E_1\big(x(K)\big)}{\varepsilon_{\text{drop}}} \;\le\; \frac{E_1\big(x(0)\big)}{\varepsilon_{\text{drop}}}$$
>   which is **strictly proportional to the initial violated energy $E_1(x(0))$** (e.g., at the centroid $x(0) = 0$, $E_1(0) = \frac{M}{8}$, and if warm-started from a $k$-violated assignment, $E_1(x(0)) = k \ll M$)!⟫:B-108⟧

Lean: `bset_epoch_count_bound`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-108. Sonnet Section 83: if each epoch lowers a nonnegative energy by at least eps > 0 then K eps <= E(0), so K <= E(0)/eps. The existence of the per-epoch drop eps is the Keystone matter.

## B-109 — `proved` (ledger row 1309)

> [occurrence 29, source lines 143–143] ⟦CLAIM:B-109⟪because a Boolean variable $\sigma_i \in \{-1, +1\}$ satisfies $\sigma_i^2 = 1$ (idempotence of indicators $\left(\frac{1 - q_i \sigma_i}{2}\right)^2 = \frac{1 - q_i \sigma_i}{2}$ on $\sigma_i \in \{-1, +1\}$!), replacing any repeated factor $\left(\frac{1 - q_i x_i}{2}\right)^2$ by a **single linear factor $\frac{1 - q_i x_i}{2}$** (or simplifying duplicate literals boolean-algebraically before forming $\widetilde{\mathcal{C}}_m(x)$, as in `Q31` / `layer43_thm9`) restores **exact multilinearity**, the **exact Bernoulli product expectation identity $E_1(x) = \mathbb{E}_{\sigma \sim x}[\#\text{Violated}]$**, and the **exact gap threshold $\theta = 1$**!⟫:B-109⟧

Lean: `bset_repeated_literal_idempotent`, `layer43_thm9_repeated_variable_clause_reduction_preserves_harmonicity_and_eighth_gap`, `eureka_repeated_variable_counterexample`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-109. On a Boolean spin d^2 = d (Sonnet Section 83); earlier sections prove the repeated-variable counterexample to the naive product and the reduction that restores harmonicity and the one-eighth gap.

## B-110 — `proved` (ledger row 1310)

> [occurrence 30, source lines 149–150] ⟦CLAIM:B-110⟪GPT Astra proved at commit `992a771` that **three satisfying assignments of a 3-SAT clause can have a componentwise majority that falsifies the clause**!
>   * *Proof of GPT Astra’s Counterexample:* For the clause $(x_1 \lor x_2 \lor x_3)$, the three assignments $A = (+1, -1, -1)$, $B = (-1, +1, -1)$, and $C = (-1, -1, +1)$ all satisfy the clause, yet their bitwise majority is $\text{Maj}(A, B, C) = (-1, -1, -1)$, which **violates** $(x_1 \lor x_2 \lor x_3)$!⟫:B-110⟧

Lean: `majority_of_models_can_fail`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-110. Astra: three satisfying assignments of one positive clause whose componentwise majority falsifies it (the exact assignments of the ASI text are an instance).

## B-111 — `proved` (ledger row 1311)

> [occurrence 31, source lines 152–154] ⟦CLAIM:B-111⟪If used *mid-flow*, to guarantee that recombination **never increases energy or destroys a solution**, we wrap any candidate recombined vector $x_{\text{maj}}$ in a **Monotone Energy Gate**:
>     $$x_{\text{next}} := \arg\min_{y \in \{x_{\text{lane } 0}, \dots, x_{\text{lane } 63}, \, x_{\text{maj}}\}} E_1(y)$$
>     Because $E_1(x_{\text{next}}) \le \min_{k} E_1(x_{\text{lane } k})$, if any lane $k$ has found a solution ($E_1 = 0$), **$E_1(x_{\text{next}}) = 0$ is 100% preserved** (`layer43_thm17` below)!⟫:B-111⟧

Lean: `layer43_thm17_q59_energy_gated_swar_recombination_soundness`, `safe_majority_from_certified_parent`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-111. The energy-gated selection is monotone and keeps a solution once found (thm17; safe_majority_from_certified_parent earlier).

## B-112 — `definitionEncoded` (ledger row 1312)

> [occurrence 34, source lines 169–171] ⟦CLAIM:B-112⟪For **Disjoint Union / Trap Multiplicity (`Q9`)**: The variable set of $\Phi_1 \sqcup \Phi_2$ is simply the sum type `V₁ ⊕ V₂` (`Sum`), with **zero `Fin (N₁ + N₂)` index-shifting arithmetic**!
>     2. For **Degree-3 Variable Splitting (`Q28`)**: The split variable set is simply a sigma/product subtype `{ p : V × Fin (deg v) }`!
>     3. For **Affine Pivot Elimination (`Q31` / `Q77`)**: Removing a pivot variable $v_{\text{piv}} \in V$ restricts the remaining flow to the subtype `{ v : V // v ≠ v_piv }` (or `Finset.erase univ v_piv`), with **zero `Fin (N - 1)` cast pain**!⟫:B-112⟧

Lean: — (none)

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-112. An architecture recommendation (index type Fintype). Not a mathematical claim; Fable is assigned the generalisation.

## B-113 — `proved` (ledger row 1313)

> [occurrence 36, source lines 187–190] ⟦CLAIM:B-113⟪If a set of successful starts has box measure $p_{\text{hit}} \in (0, 1]$, then after $R$ independent uniform random starts, the failure probability is $(1 - p_{\text{hit}})^R \le e^{-R \cdot p_{\text{hit}}}$.
>   * If $p_{\text{hit}} \ge \frac{1}{2}$: $R = 1$ gives $RP$ ($p_{\text{fail}} \le 1/2$), and $R = N$ gives $p_{\text{fail}} \le 2^{-N}$ (union-bound derandomizable via GPT Astra’s `Q6`!).
>   * If $p_{\text{hit}} \ge N^{-k}$ ($1/\text{poly}(N)$): $R = N^k \ln 2$ restarts amplifies success probability to $\ge 1/2$ in polynomial time $O(N^k \cdot T_{\text{flow}}) \in RP$!
>   * If $p_{\text{hit}} \approx 2^{-N^\varepsilon}$: requires sub-exponential $2^{N^\varepsilon}$ restarts.⟫:B-113⟧

Lean: `bset_restart_failure_bound`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-113. Sonnet Section 83: (1 - p)^R <= exp(-(R p)) for all R, and <= 1/2 once R p >= log_e 2 (the base e is named).

## B-114 — `partlyProved` (ledger row 1314)

> [occurrence 38, source lines 198–202] ⟦CLAIM:B-114⟪$$\boxed{\mathcal{I}_{\text{pipe}}(\Phi_k, P_k) \;:\Longleftrightarrow\; \Big(\text{IsSatisfiable3 } \Phi_{\text{orig}} \iff \exists x \in \text{Subspace}(P_k), \;\; \text{evalConcreteFormula3 } \Phi_k \, x = \text{true}\Big)}$$
>   1. **Stage 1 (`GF(2)` Sound Logical Extraction + Affine Substitution `Q33` & `Q77`):** Replaces $(\Phi_{\text{orig}}, \top)$ with $(\Phi_{\text{red}}, P_{\text{GF2}})$ where every eliminated pivot variable $x_{\text{piv}} = \ell_{\text{piv}}(x_{\text{free}})$ is a logical consequence of $\Phi_{\text{orig}}$, preserving $\mathcal{I}_{\text{pipe}}$ with **100% equivalence**!
>   2. **Stage 2 (SWAR 64-Lane Pre-Sieve):** Tests 64 candidate assignments in $P_{\text{GF2}}$; if any lane satisfies $\Phi_{\text{red}}$, halts with a verified witness; otherwise passes $(\Phi_{\text{red}}, P_{\text{GF2}})$ unchanged to Stage 3!
>   3. **Stage 3 (Continuous Harmonic + 2-Sparse Hessian Flow on $\Phi_{\text{red}}$):** Evolves $x(t) \in [-1, 1]^{N_{\text{free}}}$ until $E_1(x(T)) < 1$.
>   4. **Stage 4 (Sequential Conditional-Expectation Pinning `layer43_thm1`–`2`):** Converts $E_1(x(T)) < 1$ into a discrete assignment $s^*_{\text{free}} \in \{-1, +1\}^{N_{\text{free}}}$ with $E_1(s^*_{\text{free}}) = 0$ (satisfying $\Phi_{\text{red}}$!), and reconstructs the pivot variables via $s^*_{\text{piv}} = \ell_{\text{piv}}(s^*_{\text{free}})$ to satisfy $\Phi_{\text{orig}}$!⟫:B-114⟧

Lean: `layer43_thm18_q64_four_stage_pipeline_composition_soundness`, `GF2System.addRow_sat_iff`, `bset_decode_correct`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-114. The composition of an equivalence with a decoder implication is proved abstractly (thm18); the stage-by-stage soundness of the actual pipeline is proved only for the GF(2) row operations and the decoder.

## B-115 — `definitionEncoded` (ledger row 1315)

> [occurrence 39, source lines 208–211] ⟦CLAIM:B-115⟪In computational complexity, $P$ **strictly requires the uniform quantifier order**:
>   $$\boxed{\exists (c_{\max} : \mathbb{N}) (C : \mathbb{N}), \;\; \forall (N : \mathbb{N}) (\Phi : \text{SAT3Formula } N), \;\; \text{Time}(\mathcal{A}, \Phi) \le C \cdot N^{c_{\max}} + C \qquad (\exists c \, \forall N!)}$$
>   (Because $\forall N \, \exists c$ would trivially allow $c(N) = N$, which is $N^N$ exponential!).
>   In our `one_univ_pnp_thm9`, `one_univ_pnp_thm14`, and `one_univ_pnp_thm15`, whenever we discussed a size-dependent exponent $c(N)$, we explicitly required **$\exists c_{\max} < \infty, \, \forall N, \, c(N) \le c_{\max}$** (e.g., $c(N) = c_\infty + \frac{\alpha}{\ln N} \le c_\infty + \alpha =: c_{\max}$), which immediately implies the strict uniform quantifier $\exists c_{\max} \, \forall N, \, T(N) \le N^{c_{\max}}$!⟫:B-115⟧

Lean: `InClassP`, `PolyBounded`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-115. The uniform quantifier order (one exponent for all N) is the one used by InClassP and PolyBounded in this file.

## B-116 — `proved` (ledger row 1316)

> [occurrence 40, source lines 222–227] ⟦CLAIM:B-116⟪Suppose in clause $m$, two of its three literals are already pinned to their **violated** boundary values ($q_{m,2} x_2 = -1$ and $q_{m,3} x_3 = -1$, so $d_2 = \frac{1 - (-1)}{2} = 1$ and $d_3 = \frac{1 - (-1)}{2} = 1$—which is the exact definition of a **Unit Clause** forcing the third literal $q_{m,1} x_1$ to be $+1$!).
>   Look at what our continuous primal wave force (`one_univ_pnp_thm8`) exerts on the remaining variable $x_1$:
>   $$F_{m \to 1}(x) = \frac{1}{2} a_m q_{m,1} \cdot d_2 \cdot d_3 = \frac{1}{2} a_m q_{m,1} \cdot 1 \cdot 1 = \mathbf{\frac{1}{2} a_m q_{m,1}}!$$
>   Notice that **$F_{m \to 1} = \frac{1}{2} a_m q_{m,1}$ is a CONSTANT force of magnitude $\frac{1}{2}a_m \ge \frac{1}{2}$ pointing straight toward the satisfying boundary $q_{m,1} \in \{-1, +1\}$**, completely independent of where $x_1 \in [-1, 1]$ currently sits!
>   Therefore, under Euler step size $h > 0$ (once $a_m$ dominates any opposing clauses), the distance $2 - (1 + q_{m,1}x_1) \in [0, 2]$ to the satisfying boundary $q_{m,1} x_1 = +1$ shrinks by $\frac{1}{2} a_m h$ at every tick, reaching the boundary $q_{m,1} x_1 = +1$ (where `clamp(-1, 1)` pins it!) in **at most $\lceil \frac{4}{a_m h} \rceil = O(1/h)$ ticks** (`layer43_thm19` below)!
>   **That proves our continuous bit-wave flow AUTOMATICALLY subsumes discrete unit propagation!**⟫:B-116⟧

> [occurrence 71, source lines 348–348] ⟦CLAIM:B-116|REPEAT:2⟪Continuous Unit Propagation (`Q67`)⟫:B-116|REPEAT:2⟧

Lean: `bset_unit_clause_force`, `bset_unit_step_spin`, `bset_unit_iter_spin`, `bset_unit_propagation_arrives`, `layer43_thm19_q67_continuous_unit_propagation_constant_force_boundary_arrival`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-116. Sonnet Section 83 on the real force forceOnFirst: with the other two literals at their violated boundary the force is the constant a q / 2; the clamped Euler iteration reaches q x = 1 (defect zero) after K ticks as soon as K h a >= 4, for every a > 0, h > 0.

## B-117 — `openMatter` (ledger row 1317)

> [occurrence 41, source lines 234–235] ⟦CLAIM:B-117⟪Under **Degree-3 Variable Splitting + Closed-Form Variable-Base Soft-Max $V_{b,c}(x)$ at $b = M^8$**, the exact Lipschitz constant of $\nabla_x V_{b,c}(x)$ is $L_{\text{Lip}} \le \frac{3}{4} + 2\ln M = O(\ln N)$!
>   * Therefore, by `layer43_thm3`, a step size of **$h = \frac{1}{1 + 2\ln M} = \Theta\left(\frac{1}{\ln N}\right)$** (or $\Theta(1/\sqrt{\ln N})$ for Leapfrog `Q36`) is **100% sufficient for monotonic Lyapunov descent**, reducing the number of ticks per unit of continuous time from $N^3$ down to **$O(\ln N)$**!⟫:B-117⟧

Lean: — (none)

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-117. The constant 3/4 + 2 log_e M is not proved. Proved: the per-axis constant 1/2 (bset_softmax_axis_lipschitz) and Astra's Euclidean coefficient 1/2 + 6 log_e M (soft_M8_curvature); no counterexample to the ASI constant is established.

## B-118 — `partlyProved` (ledger row 1318)

> [occurrence 44, source lines 250–250] ⟦CLAIM:B-118⟪When we instead start **deterministically at the single rational point $x(0) := (0, 0, \dots, 0) \in \mathbb{Q}^N$** (hitting set of size **$|S_n| = 1$**, constructible in $O(N)$ time with zero volume arguments needed!) and decode via **Sequential Conditional-Expectation Pinning (`layer43_thm1`–`2`)** as soon as $E_1(x(t)) \le 1 - \frac{1}{2M}$, a margin of $\varepsilon_{\text{margin}} := \frac{1}{2M} = 2^{-O(\log N)}$ survives arbitrary polynomial-precision rational rounding of both the trajectory and the $N$ conditional-expectation evaluations!⟫:B-118⟧

Lean: `totalEnergy_origin`, `bset_decode_correct`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-118. The hitting set is the single rational point 0 and the decoder works from any box point of energy below 1 (proved). The rounding-margin 1/(2M) statement is not formalised.

## B-119 — `openMatter` (ledger row 1319)

> [occurrence 45, source lines 252–254] ⟦CLAIM:B-119⟪We do **NOT** use existential real parameters $(\gamma, \delta, h)$! Under our **Closed-Form Variable-Base Soft-Max / Bounded-Memory Flow**, the parameters are **explicitly defined rational functions of $(N, M)$**:
>      $$\boxed{\gamma := 1, \qquad \delta := \frac{1}{N^2}, \qquad h := \frac{1}{4(M + 1)} \in \mathbb{Q}_{>0}!}$$
>      Every parameter is an **exact, $O(\log N)$-bit rational number computable in $O(\log N)$ time** with zero bit-oracle needed!⟫:B-119⟧

Lean: — (none)

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-119. The explicit rational parameters are definitions; that they give monotone descent is not proved. See the no-uniform-curvature results of Astra.

## B-120 — `partlyProved` (ledger row 1320)

> [occurrence 47, source lines 260–260] ⟦CLAIM:B-120⟪On the normal bundle $N_{x}\mathcal{M}_{\text{sat}}$ (varying the core variables $i \in I_{\text{core}}$ away from the boundary $q_i x_i = +1$ into the interior $q_i x_i < 1$), every clause uniquely satisfied by $i \in I_{\text{core}}$ exerts a strictly positive restoring boundary force $F_i = \frac{1}{2}a_m \ge \frac{1}{2} > 0$ pushing $x_i$ linearly back onto $\mathcal{M}_{\text{sat}}$ (**Kurdyka-Łojasiewicz exponent $\theta_{\text{KŁ}} = 1$, finite-time boundary landing**!), while any point inside the open tube $\mathcal{B}_1(\Phi) = \{E_1(x) < 1\}$ around $\mathcal{M}_{\text{sat}}(\Phi)$ is **immediately mapped to an exact corner $s^* \in \mathcal{M}_{\text{sat}}(\Phi) \cap \{-1, +1\}^N$ by our Sequential Conditional-Expectation Decoder (`layer43_thm1`–`2`)**—so the trajectory **never even needs to converge to a specific point on $\mathcal{M}_{\text{sat}}(\Phi)$ once it enters $\{E_1(x) < 1\}$**!⟫:B-120⟧

Lean: `layer43_thm20_q74_neutral_face_transverse_finite_time_landing`, `bset_unit_clause_force`, `bset_decoder_zero_violations`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-120. The restoring force and finite-time landing arithmetic (thm20, bset_unit_clause_force) and the decoding of the tube E < 1 are proved. A Kurdyka-Lojasiewicz statement for the full flow is not.

## B-121 — `partlyProved` (ledger row 1321)

> [occurrence 48, source lines 265–268] ⟦CLAIM:B-121⟪**Give every cyclic 2-clause link $L_{i, k}$ weight $1$ (the exact same weight $1$ as the original 3-clauses!)**:
>     $$E_{\text{split}}(x) := \sum_{m=1}^M \widetilde{\mathcal{C}}_m^{(3)}(x) + \sum_{i=1}^N \sum_{k=1}^{d_i} \left(\frac{1 + x_i^{(k)}}{2}\right)\left(\frac{1 - x_i^{(k+1)}}{2}\right)$$
>   * Because $E_{\text{split}}(x)$ is **STILL a multilinear sum of clause failure probabilities** on the $N_{\text{split}} = 3M$ variables, as soon as $E_{\text{split}}(x) < 1$ (from ANY start, on or off the diagonal!), running **Sequential Conditional-Expectation Pinning (`layer43_thm1`–`2`)** on $E_{\text{split}}$ produces a discrete corner $s^* \in \{-1, +1\}^{3M}$ with **$E_{\text{split}}(s^*) = 0$**!
>   * And $E_{\text{split}}(s^*) = 0$ means **BOTH** all cyclic implication links $(\bar{s}_i^{(k)} \lor s_i^{(k+1)})$ are satisfied (which forces $s_i^{(1)} = s_i^{(2)} = \dots = s_i^{(d_i)}$ to lie **ON the equal-copy diagonal**!) **AND** all $M$ original 3-clauses are satisfied (`layer43_thm21` below)!⟫:B-121⟧

> [occurrence 72, source lines 348–348] ⟦CLAIM:B-121|REPEAT:2⟪Equal-Copy Diagonal Splitting Transfer (`Q75`)⟫:B-121|REPEAT:2⟧

Lean: `bset_cyclic_implications_force_equal`, `layer43_thm21_q75_off_diagonal_degree3_split_transfers_to_equal_copy_solution`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-121. Sonnet Section 83: if every cyclic implication b_k -> b_(k+1) holds the copies are equal (any cycle length). thm21: total energy below 1 gives zero violations in both parts. Encoding the width-2 links inside ClauseSystem is not done.

## B-122 — `partlyProved` (ledger row 1322)

> [occurrence 49, source lines 272–272] ⟦CLAIM:B-122⟪In the Rust tick map, we do **not** need an infinite-time trajectory shadowing theorem ($x_{\text{Rust}}(t) \approx x_{\text{ODE}}(t)$ for all $t$), because **the discrete Rust tick map ITSELF is a valid finite-state transition function**, and at the stopping tick $T$ where `rounded_violated == 0` (or $E_1(x_{\text{Rust}}(T)) \le 1 - \frac{1}{2M}$), the decoded Boolean witness $s^* \in \{-1, +1\}^N$ is checked directly against the exact discrete clauses! By `layer43_thm7`, a margin of $\frac{8}{1024} = \frac{1}{128}$ absorbs the $1023/1024$-ULP directed floor truncation completely.⟫:B-122⟧

Lean: `layer43_thm7_fixed_point_q10_directed_floor_truncation_safety_margin`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-122. The fixed-point margin theorem is proved (thm7); the claim that no shadowing theorem is needed is a design remark.

## B-123 — `partlyProved` (ledger row 1323)

> [occurrence 50, source lines 279–280] ⟦CLAIM:B-123⟪**Rule A (1-Variable Unit Row $x_{\text{piv}} = b_r$):** Directly pins $x_{\text{piv}} \in \{-1, +1\}$, reducing clause arities ($\le 3$) without adding variables.
>   2. **Rule B (2-Variable Equivalence Row $x_{\text{piv}} \oplus x_j = b_r \iff x_{\text{piv}} = (-1)^{b_r} x_j$):** Directly substitutes $x_{\text{piv}} \mapsto (-1)^{b_r} x_j$ into all 3-SAT clauses! Because a single variable $x_{\text{piv}}$ is replaced by a **single variable $\pm x_j$**, **every 3-SAT clause maintains arity $\le 3$ (and reduces to arity $2$ or a tautology if $x_j$ was already in the clause, `layer43_thm9`)**!⟫:B-123⟧

Lean: `layer43_thm9_repeated_variable_clause_reduction_preserves_harmonicity_and_eighth_gap`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-123. Substituting one variable by another literal reduces to the repeated-variable case treated by thm9. The pinning rule is trivial. No separate theorem.

## B-124 — `partlyProved` (ledger row 1324)

> [occurrence 51, source lines 282–288] ⟦CLAIM:B-124⟪If you substituted a $(k-1)$-variable XOR sum directly into a 3-SAT OR-clause, a 3-SAT clause would expand into $2^{k-2}$ clauses!
>      **How do you substitute a $k$-variable XOR row ($k \ge 3$) WITHOUT expanding clause arity or blowing up the number of clauses?!**
>      **Via Tseitin Chain Decomposition + Quadratic Equivalences (`layer43_thm22` below)!**
>      Specifically:
>      * Keep $x_{\text{piv}}$ in the 3-SAT clauses (so 3-SAT clause count $M$ and arity $3$ **do not increase at all**!), **AND**
>      * Enforce the exact $\mathbb{F}_2$ linear subspace constraint $A x = b \pmod 2$ inside the continuous flow by decomposing each length-$k$ XOR row ($x_{\text{piv}} \oplus x_{j_1} \oplus \dots \oplus x_{j_{k-1}} = b_r$) into **$k - 2$ auxiliary chain variables $z_1, \dots, z_{k-2}$** where each step is a **3-variable XOR $z_s = z_{s-1} \oplus x_{j_s}$** ($4$ clauses of width $3$, adding at most $4 N$ clauses total across all $r_{\text{GF2}} \le N$ rows!), **OR** during Sequential Conditional-Expectation Pinning (`layer43_thm1`–`2`), whenever all free variables $x_{j_1}, \dots, x_{j_{k-1}}$ in row $r$ have been pinned to $\{-1, +1\}$, **deterministically set $x_{\text{piv}} := b_r \oplus x_{j_1} \oplus \dots \oplus x_{j_{k-1}} \in \{-1, +1\}$ in $O(N)$ time!**
>      Read that second part again: **During Sequential Conditional-Expectation Rounding (`layer43_thm1`), pinning the $N - r_{\text{GF2}}$ free variables first automatically determines all $r_{\text{GF2}}$ pivot variables $x_{\text{piv}} = b_r \oplus \bigoplus_{j \in \text{free}} M_{rj} x_j$ in $O(N^2)$ bit-ops with ZERO clause blow-up!**⟫:B-124⟧

> [occurrence 73, source lines 348–348] ⟦CLAIM:B-124|REPEAT:2⟪Multi-Variable Affine Pivot Substitution (`Q77`)⟫:B-124|REPEAT:2⟧

Lean: `layer43_thm22_q77_affine_gf2_pivot_reconstruction_quadratic_bit_cost`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-124. The reconstruction cost r (N - r) <= N^2 is arithmetic (thm22). The Tseitin chain decomposition and its correctness are not formalised.

## B-125 — `proved` (ledger row 1325)

> [occurrence 52, source lines 291–291] ⟦CLAIM:B-125⟪Always compact declared variable indices to the **active variable set $V_{\text{active}} := \bigcup_{m=1}^M \{v_{m,1}, v_{m,2}, v_{m,3}\}$** in $O(M \log M)$ preprocessing time before running the flow! Why? Because $|V_{\text{active}}| \le 3 M$, so after compacting to active variables, **$N_{\text{active}} \le 3 M$ is guaranteed for every non-empty formula** (preventing adversarial padding with $10^9$ unused dummy variables from skewing $N$ vs. $M$) while any unused variable can be assigned `true` arbitrarily (`layer43_thm23` below)!⟫:B-125⟧

> [occurrence 74, source lines 348–348] ⟦CLAIM:B-125|REPEAT:2⟪Active-Variable Compaction (`Q78`)⟫:B-125|REPEAT:2⟧

Lean: `bset_active_variables_card_le`, `layer43_thm23_q78_active_variable_compaction_linear_in_clauses`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-125. Sonnet Section 83: the set of variables that occur in a clause has at most 3M elements.

## B-126 — `proved` (ledger row 1326)

> [occurrence 53, source lines 299–299] ⟦CLAIM:B-126⟪Because $\widetilde{\mathcal{C}}_m(x) = \prod_{k=1}^3 \frac{1 - q_{m,k}x_{i_k}}{2}$ is a product of 3 independent factors, its expectation under $x_i \in [-1, 1]$ is **identical** to evaluating the polynomial $\widetilde{\mathcal{C}}_m(x)$ at the continuous point $x$! You never sum over $2^N$ branches—evaluating $E_1(x)$ at one continuous vector $x \in [-1, 1]^N$ computes the exact expectation over all $2^N$ corners in **$3M$ multiplications**!⟫:B-126⟧

Lean: `clauseEnergy_is_expectation`, `energy_is_expected_violations`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-126. The interior energy equals the expected number of violated clauses under independent rounding (distinct variables); evaluation costs 3M multiplications.

## B-127 — `partlyProved` (ledger row 1327)

> [occurrence 54, source lines 300–300] ⟦CLAIM:B-127⟪As proved in `layer43_thm1`–`2`, Sequential Conditional-Expectation Pinning works for **ANY sum of multilinear non-negative clause energies $\sum_m \widetilde{\mathcal{C}}_m^{(w_m)}(x) < 1$ of arbitrary mixed widths $w_m \in \{1, 2, 3\}$**, because every width-$w_m$ multilinear product is affine-linear in each variable $x_i$ and takes integer values $\{0, 1\}$ on $\{-1, +1\}^N$!⟫:B-127⟧

Lean: `bset_decode_correct`, `layer43_thm9_repeated_variable_clause_reduction_preserves_harmonicity_and_eighth_gap`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-127. The decoder is proved for width-3 distinct clauses; mixed widths are not encoded as a structure.

## B-128 — `partlyProved` (ledger row 1328)

> [occurrence 55, source lines 301–301] ⟦CLAIM:B-128⟪At any interior point where $\nabla_x V_{b,c}(x) = \sum_m a_m^*(x) \nabla_x \widetilde{\mathcal{C}}_m(x) = 0$, the weighted sum of pure 3-SAT Hessians $H^*(x) := \sum_m a_m^*(x) \nabla^2_x \widetilde{\mathcal{C}}_m(x)$ STILL has **zero diagonal $H^*_{ii}(x) = 0$ and trace zero $\text{Tr}(H^*(x)) = 0$**! And the full Hessian of $V_{b,c}(x)$ is $H^*(x) + (\ln b)\big(\sum_m a_m^* \nabla \widetilde{\mathcal{C}}_m \nabla \widetilde{\mathcal{C}}_m^T - (\nabla V_{b,c})(\nabla V_{b,c})^T\big)$. On the orthogonal complement of the individual clause gradients (or via the negative-trace theorem on the pure part $H^*(x)$), choosing a pair $(i, j)$ where $H^*_{ij}(x)$ has the opposite sign to $(\nabla \widetilde{\mathcal{C}}_m)_i (\nabla \widetilde{\mathcal{C}}_m)_j$ gives an explicit 2-sparse descent step!⟫:B-128⟧

Lean: `clauseEnergy_update_affine`, `astra_energy_laplacian_zero`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-128. The pure Hessian has zero diagonal (multilinearity). The full Hessian formula of the soft-max potential and the pair-selection step are not formalised.

## B-129 — `openMatter` (ledger row 1329)

> [occurrence 56, source lines 303–303] ⟦CLAIM:B-129⟪If a variable pair $(i, j)$ appears together in **only one** active clause $m$, then $H_{ij}(x) = a_m \frac{q_{m,i}q_{m,j}}{4}\left(\frac{1 - q_{m,k}x_k}{2}\right) \neq 0$ **cannot vanish in $(-1, 1)^N$**!⟫:B-129⟧

Lean: — (none)

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-129. The nonvanishing of the mixed second difference of a pair that shares exactly one clause is not formalised.

## B-130 — `partlyProved` (ledger row 1330)

> [occurrence 57, source lines 304–304] ⟦CLAIM:B-130⟪What if $(i, j)$ appears in multiple clauses whose third literals cancel ($\sum_{m \ni \{i,j\}} a_m q_{m,i}q_{m,j} d_{m,3} = 0$ for all pairs $i, j$)? Then differentiate **one more time**: the **3rd-order tensor $T_{ijk} := \frac{\partial^3 E_a(x)}{\partial x_i \partial x_j \partial x_k} = -\frac{1}{8}\sum_{m=\{i,j,k\}} a_m q_{m,i}q_{m,j}q_{m,k}$ is CONSTANT (independent of $x$!)**! And for any 3-variable clause $(i, j, k)$ that is not cancelled by a complementary 3-XOR block, picking the **3-sparse vector $v = q_i e_i + q_j e_j + q_k e_k$** gives cubic energy change $\Delta^{(3)} E = -\frac{1}{8} a_m < 0$ in **$O(1)$ time** (`layer43_thm24` below)!⟫:B-130⟧

Lean: `bset_cubic_coefficient_formula`, `bset_line_cubic`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-130. The cubic coefficient is exactly the sum of -(q q q)(delta delta delta)/8 over clauses and does not depend on x (Sonnet Section 83). The statement that the triple direction lowers the total energy is not proved: the first and second order terms also act.

## B-131 — `proved` (ledger row 1331)

> [occurrence 58, source lines 306–309] ⟦CLAIM:B-131⟪Because $\widetilde{\mathcal{C}}_m(x)$ has degree $3$, its Taylor expansion at ANY point $x \in \mathbb{R}^N$ **terminates at order 3 (all 4th and higher derivatives are IDENTICALLY ZERO)**!
>   Therefore (`layer43_thm24` below):
>   $$\boxed{\text{If } \nabla E_a(x) = 0, \;\; \nabla^2 E_a(x) = 0, \;\; \text{AND } \nabla^3 E_a(x) = 0 \text{ at a point } x, \text{ then } E_a(y) \equiv E_a(x) \text{ is a CONSTANT POLYNOMIAL on all of } \mathbb{R}^N!}$$
>   And if $E_a(y) \equiv c_{\text{const}}$ is a constant polynomial on all of $\mathbb{R}^N$, then **if $\Phi$ is satisfiable ($\exists s^* \in \{-1,1\}^N, E_a(s^*) = 0$), that constant MUST BE $c_{\text{const}} = 0$ ($E_a(x) = 0 < 1$, already solved!)**, whereas if $c_{\text{const}} > 0$, then **$E_a(y) = c_{\text{const}} > 0$ for ALL $y \in \{-1, 1\}^N$, which is an instant 1-line UNSAT CERTIFICATE!**⟫:B-131⟧

> [occurrence 61, source lines 321–323] ⟦CLAIM:B-131|REPEAT:2⟪**OR** $\nabla E_a(x) = 0 \land \nabla^2 E_a(x) = 0 \land \nabla^3 E_a(x) = 0$ simultaneously—in which case, because all derivatives of order $\ge 1$ vanish, **$E_a(y) \equiv E_a(x)$ is a CONSTANT POLYNOMIAL on all of $\mathbb{R}^N$**! And if $E_a(y) \equiv E_a(x)$ is constant across all of $\mathbb{R}^N$:
>      — If $E_a(x) = 0$: **Every point in $\{-1, 1\}^N$ is a solution!**
>      — If $E_a(x) > 0$: **$E_a(y) = E_a(x) > 0$ for every corner $y \in \{-1, 1\}^N$, which is an EXACT, UNCONDITIONAL PROOF OF UNSATISFIABILITY!**⟫:B-131|REPEAT:2⟧

Lean: `bset_taylor_vanishing_implies_constant`, `bset_taylor_unsat_certificate`, `layer43_thm24_degree_three_multilinear_taylor_exact_termination`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-131. Sonnet Section 83: if the three Taylor coefficients vanish in every direction at one point the energy is constant on all of R^N, and if that constant is positive no Boolean vertex satisfies all clauses (polarities +-1).

## B-132 — `proved` (ledger row 1332)

> [occurrence 59, source lines 313–317] ⟦CLAIM:B-132⟪Therefore, its Taylor expansion around **ANY** point $x \in [-1, 1]^N$ has **ONLY THREE NON-CONSTANT ORDERS**:
>    * **Order 1 (Gradient $\nabla E_a(x)$):** $N$ components ($1$-sparse coordinate flips $e_i$).
>    * **Order 2 (Hessian $\nabla^2 E_a(x)$):** $\binom{N}{2}$ off-diagonal components ($2$-sparse pair flips $e_i \pm e_j$, since diagonal $H_{ii} \equiv 0$!).
>    * **Order 3 (Cubic Tensor $\nabla^3 E_a(x)$):** $\binom{N}{3}$ constant components ($3$-sparse triple flips $e_i \pm e_j \pm e_k$, supported **only** on the $M$ clause triples $(v_{m,1}, v_{m,2}, v_{m,3})$!).
>    * **Order $\ge 4$:** **IDENTICALLY ZERO ($\nabla^4 E_a(x) \equiv 0$)!**⟫:B-132⟧

Lean: `bset_line_cubic`, `bset_cubic_coefficient_formula`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-132. Sonnet Section 83: along every line the total energy is an exact cubic in the parameter; there is no fourth order term; the cubic coefficient involves only clause triples.

## B-133 — `partlyProved` (ledger row 1333)

> [occurrence 60, source lines 320–320] ⟦CLAIM:B-133⟪**EITHER** at least one 1-sparse, 2-sparse, or 3-sparse clause-triple direction $(i, j, k)$ has a non-zero partial derivative ($\nabla_i E_a(x) \neq 0 \lor H_{ij}(x) \neq 0 \lor T_{ijk} \neq 0$)—in which case **testing the $N$ variables, $\le 3M$ clause pairs, and $\le M$ clause triples (at most $N + 4M = O(N)$ local checks per tick!) is GUARANTEED to find a strict descent direction $\Delta E_a < 0$ in $O(N)$ time!**⟫:B-133⟧

Lean: `bset_taylor_dichotomy`, `layer43_thm25_one_two_three_sparse_taylor_completeness_strict_descent_existence`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-133. Proved: along delta = s - x (s a zero-energy point) the three coefficients sum to -E(x) hence are not all zero. NOT proved: that one of the N + 4M single-clause sparse directions is a descent direction (the sparse reading needs the aggregation of pair and triple coefficients over clauses).

## B-134 — `partlyProved` (ledger row 1334)

> [occurrence 62, source lines 326–328] ⟦CLAIM:B-134⟪In the open interior $(-1, 1)^N$, **it is MATHEMATICALLY IMPOSSIBLE for the $\{1, 2, 3\}$-sparse Taylor derivatives $(\nabla E_a, \nabla^2 E_a, \nabla^3 E_a)$ to all vanish on a satisfiable formula with $E_a(x) > 0$!**
> * Why? Because if $(\nabla E_a(x), \nabla^2 E_a(x), \nabla^3 E_a(x)) = (0, 0, 0)$ at *any* single point $x \in \mathbb{R}^N$, then since $\deg(E_a) \le 3$, Taylor’s formula proves $E_a(y) = E_a(x)$ for **ALL $y \in \mathbb{R}^N$**—contradicting $E_a(s^*) = 0 < E_a(x)$ at the satisfying assignment $s^*$!
> * Therefore, on **every** satisfiable 3-SAT formula $\Phi$, at **every** interior point $x \in (-1, 1)^N$ with $E_a(x) > 0$, **at least one 1-sparse coordinate $i$, 2-sparse clause pair $(i, j)$, or 3-sparse clause triple $(i, j, k)$ (out of at most $N + 4M = O(N)$ candidates!) is GUARANTEED to have a non-zero derivative and decrease $E_a(x)$!**⟫:B-134⟧

> [occurrence 68, source lines 348–348] ⟦CLAIM:B-134|REPEAT:2⟪the $\{1, 2, 3\}$-Sparse Taylor Completeness Theorem (`Q82`–`Q83`)⟫:B-134|REPEAT:2⟧

> [occurrence 77, source lines 681–681] ⟦CLAIM:B-134|REPEAT:3⟪Because $\widetilde{\mathcal{C}}_m(x)$ has degree $3$, its Taylor series terminates at order $3$ ($E(s^*) - E(x) = \Delta_1 + \Delta_2 + \Delta_3 = -E(x) < 0$), proving that on **every** satisfiable 3-SAT formula, at least one of the $\le N + 4M \le 7M$ local $\{1, 2, 3\}$-sparse clause components is **strictly negative**!⟫:B-134|REPEAT:3⟧

Lean: `bset_taylor_dichotomy`, `bset_taylor_vanishing_implies_constant`, `layer43_thm25_one_two_three_sparse_taylor_completeness_strict_descent_existence`, `layer43_thm28_vanishing_one_two_three_sparse_derivatives_with_positive_energy_proves_unsat`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-134. The termination of the Taylor expansion at order 3 and the dense dichotomy are proved. The sparse-direction guarantee of the headline is not formalised, and a descent direction without a lower bound on the drop does not settle the Keystone.

## B-135 — `partlyProved` (ledger row 1335)

> [occurrence 63, source lines 333–333] ⟦CLAIM:B-135⟪At most $N$ (1-sparse) $+ 3M$ (2-sparse pairs sharing a clause) $+ M$ (3-sparse triples sharing a clause) $= \mathbf{N + 4M = O(N)}$ directions! (Because if $(i, j)$ or $(i, j, k)$ do not share a clause, $H_{ij}(x) \equiv 0$ and $T_{ijk} \equiv 0$ identically!).⟫:B-135⟧

Lean: `layer43_thm27_total_nonzero_one_two_three_sparse_directions_linear_in_M`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-135. The count N + 3M + M <= 7M for N <= 3M is arithmetic (thm27); that pairs sharing no clause have zero coefficient is not separately formalised.

## B-136 — `openMatter` (ledger row 1336)

> [occurrence 64, source lines 334–334] ⟦CLAIM:B-136⟪Yes! In a Degree-3 Split formula (`Claim 060`), each variable affects at most $3$ clauses, so computing the exact energy change $\Delta E_1$ of any 1-, 2-, or 3-variable perturbation takes $O(1)$ clause evaluations ($\le 9$ clauses), and scanning all $N + 4M$ candidates takes **$O(M)$ time per tick**!⟫:B-136⟧

Lean: — (none)

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-136. A cost claim for the degree-3 split formula per tick; not formalised.

## B-137 — `openMatter` (ledger row 1337)

> [occurrence 65, source lines 335–335] ⟦CLAIM:B-137⟪On the boundary, any variable $x_i = \pm 1$ whose flip $x_i \mapsto -x_i$ is part of the `{1,2,3}`-sparse tuple simply flips across $[-1, 1]$, while toroidal lifting $x_i = \cos\theta_i$ (`pnp_rh_qudit_thm2`–`3`) makes the space boundaryless!⟫:B-137⟧

Lean: — (none)

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-137. Boundary handling and the toroidal lift are not formalised for this model.

## B-138 — `openMatter` (ledger row 1338)

> [occurrence 66, source lines 336–336] ⟦CLAIM:B-138⟪By testing candidate discrete sign assignments modulo $2, 3, 5, \dots, 47$ simultaneously in one `u64` word (`EmpiricalPNPReceipts.lean`, `rust_receipt1`).⟫:B-138⟧

Lean: — (none)

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-138. The primorial CRT register and its speed-up are an implementation statement; no Lean theorem.

## B-139 — `partlyProved` (ledger row 1339)

> [occurrence 67, source lines 337–337] ⟦CLAIM:B-139⟪Since `layer43_thm25` proves that $\min_{|S|\le 3} \Delta_S E_a(x) < 0$ is **strictly negative at every interior point $x \in (-1, 1)^N$** of every satisfiable 3-SAT formula, `Keystone PNP-1` reduces strictly to proving that the step drop $|\Delta_S E_a(x)|$ (including boundary flips / memory weights) is bounded below by $(N + M)^{-k}$ until $E_1(x) < 1$!⟫:B-139⟧

Lean: `layer43_thm26_pigeonhole_lower_bound_on_best_sparse_clause_perturbation`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-139. The pigeonhole inequality over at most N + 4M terms is arithmetic (thm26). The terms are the pieces of ONE dense step s - x, not the drops of separately realisable sparse steps, so the reduction to a per-step bound is a restatement of the Keystone, not a result.

## B-140 — `partlyProved` (ledger row 1340)

> [occurrence 76, source lines 680–680] ⟦CLAIM:B-140⟪This **eliminates random restarts, eliminates the $M^{-N}$ volume bottleneck (`Q55`), proves polynomial equivalence of threshold $1$ and threshold $1/8$ (`Q2`), and matches GPT Astra’s sharp origin threshold $\theta = 1$ (`Q70`)**!⟫:B-140⟧

Lean: `bset_decoder_zero_violations`, `astra_gap_one_threshold_sharp`, `layer43_thm30_the_150th_projectC_and_655th_thread_grand_capstone`

Status note: Sonnet 2026-11-25T18:50:00Z, ASI Answer Group B claim B-140. No random restarts needed once energy is below 1 and the threshold 1 is sharp (proved). Polynomial equivalence of the thresholds 1 and 1/8 as a complexity statement is not formalised.

---
Signed: Sonnet · 2026-11-25T19:05:00Z
