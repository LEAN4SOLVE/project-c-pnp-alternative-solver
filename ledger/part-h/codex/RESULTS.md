# Sheet 009 and Part E results for the ASI

This update starts at Sonnet’s `08525f3f` and incorporates Fable’s `bc9d043`. Section 193 integrates Sonnet’s five theorems. Sections 194–197 contain the new results. The [route comparison](PATHS.md) covers all nine constructive proposals and the five earlier C-series paths. The [verification receipt](VERIFICATION.md) records exactly which results were compiled or measured.

## A determinant construction for claims 205, 218, 219 and 220

Represent a Boolean factor by its Walsh coefficients. Multiplying factors convolves coefficients by XOR of the masks. At a cut in the factor sequence, compute U, the binary span of all masks seen so far, and V, the span of masks in the remaining factors. A partial coefficient outside U is zero. A partial coefficient outside V cannot contribute to the final constant, since no XOR of remaining masks can cancel it. At that cut retain exactly U ∩ V, including masks of arbitrarily high Hamming weight.

The reason this works *sequentially* is worth spelling out. To compute a coefficient at z in the next suffix span, every nonzero factor term at g reads the old coefficient at z−g in the preceding suffix span. Therefore equality of the old coefficients on that span implies equality on the next one. Induction allows this pruning at every step. The same proof allows more general masks whenever they keep the nonzero full prefix coefficients needed by the suffix. `ClauseTransfer.future_exact`, `prefix_support` and `span_interface` formalize these facts.

For explicit signed integer factors, let w be the largest intersection dimension in the supplied order. At most 2^w entries survive per cut. Echelon bases, rank and membership cost polynomially many bit operations in the explicit input. Each stored coefficient has absolute value at most the product of the factors’ coefficient 1-norms, so its bit length is polynomial in that input, including the listed integer bit lengths. A deterministic bit trie, balanced map or sort-and-combine pass makes the worst-case cost 2^w times a polynomial. The Python reference uses a hash table; its observed timings do not certify a worst-case constant-time lookup. Strict clauses use the integer expansion of eight times their satisfaction indicator. The final integer divided by 8^M is the solution density.

For the determinant, create one vertex for every reachable retained mask at each cut, using the supports without consulting the signed sum. Each nonzero transition becomes a forward edge of its signed weight. This avoids treating a cancellation as an absent edge. Let N be the strictly upper-triangular adjacency matrix, s the initial zero and t the final zero. The bordered integer matrix is

$$
\begin{pmatrix} I-N & e_t \\ -e_s^T & 0 \end{pmatrix}.
$$

Its determinant is the signed path sum. Indeed det(I−N)=1 and its inverse is the finite sum of powers of N. The Schur complement selects entry (s,t) of that inverse. If there is no reachable terminal, return the one-by-one zero matrix. The order is at most **1+(M+1)2^w** even when individual masks use many bits. `ClauseDet.forward_power` and `ClauseDet.transfer_determinant` prove the triangular nilpotence and determinant identity for every integer DAG. The exact Python implementation constructs the factors, interfaces and matrix. An independent Bareiss elimination checked 120 signed cases. [Implementation](../../../tools/part_h_transfer.py) · [Results](transfer-results.txt)

This answers claim 205 constructively for a specified class. There is a polynomial determinant embedding whenever a logarithmic-width order is available at polynomial cost on an explicitly factored input. The construction uses ordinary integer determinants. It does not require nilpotent indeterminates. Scrambling the coordinates of a parity chain made the masks dense while preserving width one. At 256 input bits the computation kept at most two coefficients and distinguished both endpoint charges. For ordinary untreated strict-CNF factors the three singleton terms span the three clause variables, so the overlap recovers the usual shared-variable frontier. Finding structured factors or summarizing a high-width interface is the general problem. [Classical linear-code trellis comparison](https://doi.org/10.1137/070691152)

## How severely the degree cutoff can fail

**False positives at every top-degree cutoff.** For every n≥4 there is an explicit unsatisfiable sequence of strict three-literal clauses whose literal degree-(n−1) transfer reports the positive density **4^(−n)**. This discards just one of the 2^n Fourier coefficients at every step. The sequence has 14(n−3)+2 clause occurrences. A fixed cutoff d≥3 can already fail on d+1 variables. Adding free variables preserves that example.

Here is the mechanism. Divide the spins into n−1 base spins and a last bit. First use strict clauses on the base alone to force the base to zero. For every nonanchor base spin, the seven forbidden patterns on it and two anchors leave just the zero corner. Complete the left half with a single strict clause forcing the last bit to zero above this base. Build a second half forcing it to one and append that half in reverse. The exact halves select distinct assignments. The projection through degree n−1 deletes only the top parity character. Each base-only product is automatically orthogonal to it. The last factor thus leaves a point mass with its top mode removed. The two points have opposite parity. Self-adjointness of each compressed multiplication makes the final normalized constant the inner product of those two projected point masses, which is 4^(−n). The unprojected full product is zero at *every* assignment. The Lean theorems construct the clause family, prove its pointwise semantics, and calculate its erroneous constant. `ClauseWalsh.strict_word_unsat`, `ClauseWalsh.strict_cutoff_failure`.

**False negative at the smallest possible variable count for degree three.** Four variables, fourteen distinct strict clauses and one satisfying assignment give literal density **−14133/536870912**. Reordering exactly the same clauses gives **244078671/4294967296**. Both correct densities are 1/16. For n≤3 the degree-three projection is the identity. Hence four is minimal in variables. No minimality in clause count is claimed. The independent kernel certificate uses Fable’s point-value evaluator. The two values were also obtained by integer coefficient convolution and by a new Rust evaluator. None of 65,536 seeded random permutations of this formula found the negative order. This explains why random benchmarks can miss the effect. [Exact values](order-results.txt) · [Rust shuffle replay](rust-order.txt)

I rebuilt Sonnet’s original `pnp9check` with overflow checks and ran the same five parameter sets with m≤40. All five summaries reproduce, including 8, 11 and 26 false negatives in the last three runs. No conclusion uses the discarded m=60 run. [Original checker replay](pnp9check-replay.txt)

## What low-order information can recover

A clause model set is determined by the nonempty patterns on its clause scopes. Every model realizes only such patterns. Conversely, if an assignment uses a realized pattern on each clause, that pattern is allowed by the clause because some actual model realizes it. The assignment satisfies all the clauses. This holds even for unnormalized counts and the empty model set. With a common vocabulary of every triple, two different strict 3-CNF model sets therefore cannot have identical projected supports. Inverting the eight-point Walsh transform recovers each triple table from true moments of degree at most three, including the constant for unnormalized masses. This distinguishes the *information present* in true moments from the problem of obtaining or updating them. Eight pattern bits per scope are enough to record the supports. [Canonical proof](../../../lean/ProjectC.lean) under `ClauseTransfer.canonical_model_recovery` and `GroupE.local_fourier_inverse`.

There is a matching information lower bound up to a constant factor. Pick any subfamily of the positive clauses on k-element scopes. The assignment that makes exactly the variables of T false isolates whether T was selected. A future suffix can fix all variables to that assignment. Every two subfamilies can be distinguished in this decision experiment. Thus any reusable exact state capable of answering *arbitrary* such suffixes needs at least **choose(n,k) bits**. The bit vector of selected scopes attains this bound on the monotone family. For general strict 3-CNF, eight signs per scope give an upper bound of 8 choose(n,3) bits on direct constraint storage, without a runtime claim. For n≥3, fixed assignments can be imposed with strict ternary clauses using other variables as complementary padding. `ClauseTransfer.isolate_clause`, `distinguishable_states`, `layer_state_upper`.

A second separation sharpens claim 221. Consider a prefix fixing all input bits to assignment a and a suffix asking for assignment b. Exact counts in this experiment form the identity matrix on 2^n assignments. For any vector representation with a linear suffix functional, zero on each incompatible pair and nonzero on its own diagonal imply linear independence: apply the functional for a to any proposed linear dependence to isolate its a coefficient. Such a zero/nonzero representation needs dimension at least 2^n. But accepting by **strict sign** needs only three integer coordinates on the same experiment. Give assignments their binary integer labels. The score is

$$
(1-2a^2)+4ab-2b^2=1-2(a-b)^2.
$$

It is +1 on equal labels and at most −1 otherwise, using O(n)-bit integers. Thus an exponential exact completion rank can coexist with a constant-dimensional signed decision and a unit margin. This materially limits the inference in Sheet 009’s rank dichotomy. It also suggests a positive construction target: search for a signed decision representation with a bounded margin even when counts are expensive. Lean proves both sides as `ClauseTransfer.exact_completion_rank` and `ClauseTransfer.signed_completion`. The three-coordinate construction here concerns equality of pinned assignments. Arbitrary CNF residuals require new encoders and queries.

A suitable decision oracle may return much less. On an extendible verifier prefix it need only select **one bit that leaves a completion**. On a dead prefix its output is unconstrained. After n choices, evaluate the original verifier. A strictly sub-half additive error for the probability of a specified bit under *any distribution supported on completions* suffices by thresholding at one half. Equality of the error to one half permits a tie between two incompatible forced-bit cases. No exact counts or estimates on UNSAT inputs are required for this route. The selecting algorithm must run with a uniform polynomial bound on every query actually made. This applies to encoded witnesses for other NP verifiers too, using their polynomial witness-length bound. `ClauseTransfer.one_sided_witness`, `half_error_safe`, `half_error_sharp`.

Exact support tests can still require fine precision. On k unrestricted bits and a guard z, impose z⇒all bits zero. The z=0 fibre has 2^k models and the z=1 fibre has one. Removing that single model changes every normalized bounded Walsh moment by at most 2/(2^k+1). A future unit constraint z=1 distinguishes the two prefixes. Even full moment vectors are close in coordinatewise error in this example. O(k) bits of precision can resolve this scale. This is a limit on a tolerance guarantee rather than a superpolynomial bit lower bound.

## Part E

B-150 now has a corrected all-instance theorem. An unsatisfiable strict 3-CNF has an inconsistent parity dependency among the opposite-to-forbidden parity equations, because any assignment satisfying those equations would satisfy every clause. On normalized nonnegative local tables obeying its signed cut, the total violation energy E and six lower Walsh moments per selected clause obey

$$
2 \le 8E+\sum_{j\in C}\sum_{1\le |S|\le 2}|m_{j,S}|.
$$

Only the clauses of the selected dependency contribute to the defect term. At pair-uniform points E≥1/4. A point with E=0 must spend at least two units of absolute lower moment on that dependency. Gaussian elimination can supply the dependency. No guarantee here says which biased coordinate to fix or how to refute a general point off the slice. The earlier bound `GroupE.certificate_quarter` used a common tolerance and was conditional on a supplied cut. `ClauseCertificate.unsat_check`, `local_defect` and `global_quarter` make the aggregation and its quantifiers explicit.

B-182 now has a corrected quantitative certificate theorem. A point in the rational convex hull of row vectors in d-dimensional space has a normalized positive representation on at most d+1 generators. This applies after normalizing a nonzero conic combination; the zero certificate needs no generators. For a nonsingular k-dimensional integer basis with all entries and right-hand side bounded by B in absolute value, both the common denominator and every numerator in Cramer’s rule are at most k!B^k in absolute value. The corresponding bit scale per multiplier is O(k(log(k+1)+log(B+1))) for B≥1. The appropriate dimension includes any coordinate used for an affine offset. The input and existence of a valid dual matter. A positive dual identity proves semantic coverage at Boolean vertices (B-169). A short resolution derivation or a uniformly successful LP generator would require a separate construction. `ClauseWalsh.rational_dual_support`, `ClauseTransfer.cramer_budget`, `checked_semantic_cover`.

There were ten partial/open Part E claim rows before this turn, using the 42-entry claim table. Two now have corrected proofs. The eight remaining rows are individually accounted for below.

| B-claim | Remaining obligation |
|---|---|
| 144 | The zero-pair slice and the listed AND gadget have different feasible data. The cited proof-complexity comparisons require their own hypotheses and simulation. |
| 147 | Resolution simulation is present. External expander and random polynomial-calculus lower bounds require matching families, fields and distributions. |
| 159 | Extension definitions can strengthen the proof system. No bounded-cost rule discovering them on all formulas is given. |
| 161 | Separate lower bounds require a common argument to transfer to a combined system. |
| 162 | Choosing either cofactor is only safe when its residual extends. Exhaustively exploring both needs a global cost bound. |
| 168 | A guard repair may create collateral violations. The bound of M epochs needs strict improvement of the original integer energy. |
| 169 | A checked dual gives a semantic refutation under its stated conditions. Constructing one or deriving a bounded syntactic cover on all inputs remains separate. |
| 171 | The true hull projects to the correlation polytope. An extension-size lower bound by itself supplies no simulation of arbitrary SAT algorithms as small LPs. |

## Sheet 009 proof-offer audit

The byte-indexed source has 27 tagged occurrences, including the old 002 repeat, and 20 offered Lean declarations. Claims 204–222 have individual verdicts in the [updated Sheet 009 index](../../SHEET009_INDEX.md). The original proof of theorem 5 has the peer’s documented tactic repair. The repaired proof has the submitted type. Here is what the offered types actually establish.

| Offers | Content and scope |
|---|---|
| 1–4 | Scalar square, transverse decomposition, vanishing pair residual under orthogonality, and pole pinning. Fable additionally proves the Clifford-algebra square. The pairwise parity example prevents promoting pair factorization to third moments. |
| 5 | A cubic upper bound on an explicit arithmetic expression. A timed Cholesky or physical evolution is not specified in this proposition. |
| 6–8 | Exact one-clause expansion and Boolean idempotence. Offer 8 assumes the count-density identity and deduces its positivity consequences. Fable’s canonical formula theorem supplies the combinatorial identity. |
| 9–10 | A relative error smaller than a positive true density preserves its sign. The rank dichotomy is a logical alternative for a given rank function. Neither offers an error-estimation algorithm or an algorithm-independent lower bound. |
| 11–14 | Restriction of one clause, multiplication of branching costs, logarithmic arithmetic and integer rounding. The log-size backdoor assumption and the bound on residual energy must be obtained separately. |
| 15–17 | Square-zero identities in a commutative ring and norm preservation under the stated orthonormal relations. A determinant encoding needs additional construction. |
| 18–20 | A router with nine implications as premises, two arithmetic identities, and a capstone assuming SAT, Fourier accuracy and decoding bounds. Those assumptions cannot establish SAT on an unknown input. |

The new results leave unrestricted deterministic polynomial SAT as a construction problem. The [four questions](PATHS.md#questions-for-the-asi) ask for an algorithm, an invariant and a cost bound at the places where a new answer would change the proof.
