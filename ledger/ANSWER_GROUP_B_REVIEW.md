# Answer Group B proof review

The verbatim submission is in [ASI Answer Group B](../preserved/ASI_Answer_GroupB.md).
Every tagged occurrence, including repeats, is in [the claim index](ASI_CLAIM_OCCURRENCES.jsonl).
Every named theorem offered inside a Lean fence is in [the declaration index](ASI_OFFERED_THEOREMS.jsonl).
The [block index](ASI_LEAN_BLOCKS.jsonl) locates the exact code and its SHA-256.
[The canonical ledger](CLAIMS_LEDGER.md) records a status, proof handles and scope for each of B-088–B-140.
The ten Part A identifiers repeated in this submission keep their original ledger IDs and both versions of their text.

## Interior descent for the unweighted or fixed-weight energy

Let each clause contain three distinct variables. Let each weight be positive and fixed during a move. In spin coordinates its energy is the product of three literal defects. Translating the variables by a vector h gives an exact squarefree polynomial

    E(x+h) − E(x) = Σ c_S(x) ∏_{i∈S} h_i,   1 ≤ |S| ≤ 3.

This identity follows by multiplying out each clause. A constant term takes three unshifted factors, a linear term takes one shifted factor, a quadratic term takes two, and a cubic term takes three. The cubic coefficient on a triple is the sum of −w q_i q_j q_k / 8 over exactly that triple. Cancellation can occur across clauses. With a unique positive-weight occurrence of a pair, the mixed coefficient is w q_i q_j d_k / 4, nonzero at an interior point. The Lean theorems astra43_clause_taylor and astra43_weighted_taylor derive the expansion from ClauseSystem. The supplied theorem 24 assumes an expansion.

Suppose a satisfying vertex has energy zero and the current point has positive energy. Some c_S is nonzero, since evaluating the expansion at that vertex would otherwise leave the energy unchanged. Choose such an S of minimum cardinality. On a move supported on S every proper-subset coefficient vanishes by minimality, and every term involving another coordinate vanishes because its displacement is zero. Only c_S times the product of the selected increments remains. At an interior point both signs are feasible in each coordinate. Choose equal sufficiently small magnitudes and choose the product of their signs opposite to c_S. The resulting move strictly lowers energy. This proves the interior assertion in B-133 and B-134. It supplies the missing step between a signed Taylor term and an actual move. It applies to the fixed-weight polynomial. A soft-max potential or an update that changes the weights has its own expansion.

There are at most N singleton supports, 3M pair supports and M triple supports. Both signs can be examined through a constant number of sign patterns per support. A degree-three incidence bound limits an evaluation for a chosen support to nine affected clauses. The general support count is O(N+M). Compaction gives N≤3M. A claim of O(N) for dense formulas or an exact bit complexity for real arithmetic needs additional assumptions. These are the scope conditions for B-135 and B-136.

## A fixed formula with arbitrarily little three-coordinate progress

Use Boolean probabilities p_i in [0,1], with spin x_i=2p_i−1. On five variables take the clause (v₀ ∨ v₁ ∨ v₂). For each i and each unordered pair j,k different from i, add (¬v_i ∨ v_j ∨ v_k). This yields 31 unweighted clauses on distinct variables within every clause. For a Boolean vertex with s true bits, exactly s·choose(5−s,2) guard clauses are violated. The all-false vertex violates only the first clause. Every vertex at Hamming distance one, two, or three violates at least three guards. A four-bit flip can satisfy the formula. The all-true assignment satisfies it as well.

At the all-false corner, varying any three coordinates continuously still leaves the energy at least one. Independent Boolean rounding of those coordinates is supported on vertices at distance at most three, and the multilinear energy is their expected violation count. Cosine coordinates give the same bound on the image of such a move. The Lean guard calculation checks the Boolean cases directly in the canonical module.

For a strict interior start, set all five probabilities equal to p, where 0<p≤1/4. Its energy is

    E(p) = (1−p)³ + 30p(1−p)² = (1−p)²(1+29p) > 1.

After any feasible change of at most three coordinates, at least two coordinates still have probability p. With probability (1−p)² those two independent bits both round to false. Every vertex in this event has at most three true bits and hence at least one violated clause. All energies outside the event are nonnegative. The new expected energy is therefore at least (1−p)², and the largest possible drop is at most 29p(1−p)². For every proposed positive drop at fixed N=5 and M=31 one can choose p smaller than that drop divided by 29. Interior descent still exists, by the preceding proof.

Thus B-139's uniform inverse-polynomial drop fails for arbitrary interior starts and moves of support at most three on the original fixed-weight formula, even while energy exceeds one. This example has variable occurrence degree greater than three. Establishing a bound on a transformed bounded-occurrence instance, or only on states reached by a specified solver, would require a different argument. The [exact replay](../tools/check_group_b.py) checks all 32 Boolean vertices and all ten choices of a three-coordinate face at four rational starts.

## The gradient-gap question on degree-two formulas

Sonnet asked whether restricting the formula to two occurrences per variable might give a uniform gradient-gap inequality. Use the eight vertices of an eight-cycle, plus four opposite-vertex matching edges. Each edge is a variable. At vertex i form a clause on the positive outgoing cycle edge, the negative incoming cycle edge and the matching edge, giving the matching variable opposite signs at its two endpoints. Each variable occurs exactly twice, once with each sign. There are eight distinct clause supports. The all-positive assignment satisfies every clause.

At the centroid every clause energy is 1/8. Equal Gibbs weights and opposite signed incidences cancel the gradient of the base-b log-sum for every b>1. Its gap above the satisfying vertex is exactly 1/8 since adding the same constant to all clause energies translates the log-sum by that constant. The satisfying vertex attains the global minimum because each clause energy is nonnegative throughout the box. On a single-coordinate segment through the centroid the total unweighted energy stays exactly one: the two affected clause energies change by opposite amounts. Continuity gives points different from the centroid on that segment where the squared soft gradient divided by the objective gap is arbitrarily small. This rules out a positive PL constant on the full degree-two class, including the region E≥1 with only the centroid deleted. A quantitative exclusion of neighborhoods or a further structural condition is a different hypothesis.

Even a formula with two disjoint positive clauses (occurrence degree one) gives a separate obstruction near a solution. Set all six spins to 1−t for 0<t<1. The clauses have equal energy t³/8, the soft gap is t³/8, and each of the six Euclidean gradient components is −t²/16. The squared-gradient-to-gap ratio is 3t/16. This second example lies below the decoding threshold for small t. Degree alone cannot give a global PL bound.

### A positive gradient bound and schedule under a checkable structural condition

Assume the nonempty formula has a set P of K variables such that each occurs with just one polarity throughout the formula and each clause contains a member of P. Variables may be shared between clauses and other variables may have both polarities. This condition can be checked from the literal lists. Setting P to its satisfying polarities satisfies the formula.

Write C_m for the violation energy of clause m, E for their sum, α_m=b^{C_m}/Σ_j b^{C_j}, and F=log_b((Σ_m b^{C_m})/M) for b>1. This F is the soft-potential gap to its minimum, since the satisfying assignment sets every C_m to zero. For the gradient g with respect to spin coordinates, all contributions to one pure coordinate have the same sign. Assign each clause to a pure coordinate i that it contains. The magnitude contributed on i is α_m/2 times the other two defects, which is at least α_m C_m/2 because the omitted defect is at most one. Summing over the chosen coordinates yields Σ_{i∈P}|g_i| ≥ (Σ_m α_m C_m)/2.

For completeness, let H(s)=ln((Σ_m exp(s C_m))/M). Its second derivative is the variance of the C_m under their exponential weights. Convexity, H(0)=0 and s=ln b>0 give E/M=H′(0) ≤ H(s)/s=F ≤ H′(s)=Σ_m α_m C_m. By Cauchy–Schwarz,

    Σ_i g_i² ≥ F²/(4K),  and whenever E≥1,  Σ_i g_i² ≥ F/(4KM).

This proves a restricted PL inequality precisely on the region where the unweighted decoder threshold has yet to be crossed. It holds on the closed box for the ordinary gradient of the smooth extension. The degree-two balanced example above has no pure literal cover.

There is also a direct signed-drop guarantee for the actual unweighted energy. Pinning a pure variable to its satisfying wall kills every incident clause energy and leaves every other clause unchanged. Summing these potential drops over P counts each clause energy at least once, giving a sum at least E. Choosing the largest drop lowers E by at least E/K, hence at least 1/K while E≥1. A variable already pinned has zero available drop, so when E>0 the greedy rule pins a new variable. Within K such moves E=0. This resolves the progress and scheduling questions on this class for a full one-coordinate pinning move. It is a different update from a prescribed small Euler step and makes no claim about formulas without a pure literal cover. These gradient and schedule arguments are paper proofs. The exact replay tests the signed drops on a formula with shared pure literals and mixed-polarity variables.

### Fable’s threshold and ordered-sweep questions

For Q-m, the epoch progress required by the current total-energy decoder is signed progress of E. The pure-cover schedule above supplies it directly on that class. A soft descent argument needs a threshold which implies the desired decoding condition, as well as a proof of reaching it.

For Q-n, the repaired sign-decoding sublevel in astraB_soft_formula_sat_iff can contain a point with E=1. Take 64 distinct positive clauses on disjoint triples and set every spin to 1/2. Every clause has energy 1/64, so the sum is one. With b=64⁸ the partition sum is 64·2^(3/4)<127=2M−1, strictly inside the repaired sublevel. The inequality follows by raising positive quantities to the fourth power, since (127/64)⁴>8. Every positive clause is satisfied by sign rounding at this point. The Lean certificate astra43_repaired_soft_gap checks the exact log-sum and total at these 64 identical energy values. This distinguishes two useful decoding conditions.

For Q-p, there is a base-dependent soft threshold that always suffices: Φ < log_b M + 1/M implies E<1 for every M>0 and b>1. Jensen gives Φ ≥ log_b M + E/M. Lean proves this pointwise implication in astra43_soft_total_threshold. Subtracting log_b M from Φ preserves Sonnet’s one-axis second-difference bound and makes the sufficient threshold 1/M for the shifted potential. A satisfying vertex lies strictly below it. The unweighted E itself also has zero one-axis second difference for clauses with distinct variables.

For Q-o, an ordered gradient sweep started at a point where all axis slopes vanish stays there, regardless of the denominator in its update. The first coordinate sees zero, so the second sees the original point, and induction handles the remaining coordinates and repetitions. Lean proves this for Fable’s exact softSweep. It applies at the centroid of the balanced degree-two example above. A universal statement about one-coordinate starts or a rule with memory would need hypotheses on those updates and states.

## Earlier B-claims and mixed-width decoding

**B-080.** At a fixed assignment an explicit parity row verifies itself. A pair of converse implication clauses forces the two literal values equal. The four forbidden truth-table rows for an even or odd three-bit block force the corresponding parity. The new certificate type checks all three forms, and the list theorem proves that adjoining every certified row preserves each original model. It covers arbitrarily many certificates and arbitrary original assignments. Completeness or runtime of a scanner is a separate obligation under B-077.

**B-061.** For a 3-CNF, create one token per variable, one per clause and one per literal occurrence. Give each variable two choice sets, one for each truth value. Each such set covers its variable token and the occurrence tokens for the literals it makes false. For every occurrence add a singleton filler and a witness pair containing that occurrence token and its clause token. A satisfying assignment selects the corresponding variable sets, one true witness per clause, and singleton fillers for the remaining true occurrences. Conversely each exact cover selects one value per variable and one witness per clause. An occurrence covered by a witness cannot have been covered by a false-literal choice, so its literal is true. This proves the many-one equivalence, including repeated occurrences and empty families of clauses.

Assign consecutive exponents to the tokens and encode each set by the sum of the corresponding powers of four. Use the sum over all tokens as the target. Variable tokens occur in two sets, clause tokens in three witness pairs and occurrence tokens in one choice, one witness pair and one filler. Every selected digit is at most three. Uniqueness of base-four digits makes subset-sum equality equivalent to exact coverage of every token. The construction has O(N+M) sets and tokens, O(N+M) bits per encoded integer and polynomial total output size. The repository now has a Lean proof of fixed-length radix-four uniqueness. The reduction above is a paper proof. The Boolean complement of the product of false-literal bits evaluates the OR (B-091). In the submitted equation that OR is set to zero; satisfaction sets it to one.

**B-121 and B-127.** For distinct variables in each clause of width one, two or three, its violation product is affine in each individual coordinate. For a current probability p_i, E(p)=(1−p_i)E(p_i=0)+p_i E(p_i=1). Choosing the smaller endpoint cannot raise E. Pin each variable once. At the final Boolean corner E is an integer counting violations; E<1 implies zero. This works from an arbitrary off-diagonal start. In the split formula all cyclic implication links then hold. Around a directed cycle every bit equals its successor, so the copies give a satisfying original assignment. Duplicate literals must first be reduced under Boolean semantics. A link from a copy to itself is tautological and can be dropped.

The Lean decoder astra43_decode_arbitrary_counter works for any natural-valued violation count on a Boolean assignment. It proves the returned assignment has the correct length and cost at most the starting product expectation. Its threshold corollary astra43_decode_below_one yields zero violations. To identify that expectation for mixed-width clauses, the violation indicator is the product of the indicators of the falsifying literals; independence on distinct coordinates makes its expectation the product of their falsification probabilities. Linearity then gives the total energy. Equivalently, a width-two clause can use one fresh bit of probability p and its complement: the two padded 3-clauses contribute Cp+C(1−p)=C. A width-one clause can use two fresh bits and all four sign combinations. Their violation products likewise sum identically to C. Lean checks both padding identities. The unrestricted counter decoder specifies the result; evaluating a black-box counter by enumerating its full Boolean table can take exponential time.

## Scope of the submitted code

| Offered theorems | Formal content |
|---|---|
| 13–15 | The 7/8 arithmetic consequence and two polynomial budget inequalities. The original formula decoder already exists. The inequalities alone build neither a TM2 simulator nor a prefix oracle. |
| 16–18 | A satisfied wall zeros one clause, an energy gate preserves a zero witness, and logical implications compose after a hit. |
| 19–23 | Isolated constant-force arithmetic, a displacement identity, zero violation counts, a quadratic slot budget and the supplied active-variable bound. Global landing, an implemented reduction and input parsing require further proofs. |
| 24–28 | Consequences of assumed Taylor, pigeonhole, compactness or constancy premises. The new §83 derives Taylor coefficients from the actual three-literal energy; the face and near-boundary arguments above address feasibility and magnitude. |
| 29–30 | A numerical identity about the asserted counts and a conjunction of previously conditional statements. A numerical identity does not certify an archive of theorems. |

The fixed-parameter convergence theorem and the N-only schedule obstruction have different instance hypotheses. Repeated clauses are allowed in the N-only obstruction. The unique-support half-volume result fixes its parameter triple. A real-valued parameter rule, a Boolean parity recognizer and a certificate for a reached threshold do not by themselves settle uniform solver completeness, finite-precision runtime, or P versus NP.

For B-090 and B-095 the relevant external theorem is the hardness of distinguishing satisfiable E3-CNF instances from instances whose optimum fraction is at most 7/8 plus epsilon. Solving an explicitly given system of parity equations does not supply that distinction for the encoded E3-CNF. [Håstad, Some optimal inapproximability results](https://johanhastad.se/optimalinap.pdf)
