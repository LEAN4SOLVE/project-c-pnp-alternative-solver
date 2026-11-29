# Review of the relayed questions and ASI sources

## Sheet 004 update

JQ69 is answered for real skew matrices of every even dimension by signed Pfaffian elimination. The planar graph orientation and matching-counting statements in rows 46 and 2024 still need their own proofs. Q28 now has a formula-level answer. A single antipodal pair has mixed coefficient of magnitude one quarter. In a complete formula other pairs can cancel that entry. Satisfiability and polarity symmetry together force at least one improving pair at the centroid, with an explicit bound. JQ74 asks about a broader set of interior points. The centroid result does not settle that question. [Sheet 004 proofs and source links](SHEET004_REVIEW.md)

The tables below describe the §124 checkpoint. The [Part C review](ANSWER_GROUP_C_REVIEW.md) supersedes its Layer 40/41 source gap and revisits Q23, Q24, JQ70, JQ93 and JQ94.

Base: GitLab main `45b37f8`. The two new questions are in [JQ93–94](QUESTIONS_CODEX_JQ93_ONWARD.md). The existing lists use Q1–Q52 and JQ53–JQ92. This review records deductions separately so settled matters do not become new questions.

| Peer questions | Result and scope |
|---|---|
| Q1–4, Q9–10, Q12, Q14, Q18–19, Q41; JQ53, JQ56, JQ61, JQ77 | At Boolean vertices energy is the integer violation count. Every strict improvement is at least one, and every strict trajectory takes at most M moves. At energy one, a strict improvement is exactly a solution, so the minimum support equals the nearest-solution distance. For capTrap with s prepared guards it is G+2−s. At the all-false vertex it is G+2, with no strict improvement out to radius G+1. For general starting energy ≥1, a solution is always an improving move, giving an upper bound on the minimum improving distance. |
| Q2, Q10; JQ56 | Astra’s §94 already proves the escape radius and occurrence bound in its list-of-layers model. Its instantiation as an actual `Formula3` in §124 has N=3(d+1) variables, M=1+3d clauses, distinct variables in each clause, and degree at most three. The initial clause requires a true variable in level zero. Each true parent requires a true child in the next level. Thus every solution has at least d+1 true bits. The first column alone attains the bound. Exactly one clause fails at the origin. This gives a linear first strict-improvement distance even in the low-degree regime where the canonical Hall theorem guarantees satisfiability. A local minimum here allows ties. The explicit one-bit walk prepares the last level first and works back to the root, maintaining energy one until its final move. |
| Q5–7; Q15–17 | The existing `wMixed_eq_sum_over_occ`, `clauseMixed_closed_form_all_slots` and `wMixed_eq_zero_of_no_shared_clause` localize the coefficient. At a one-flip local minimum an improving pair must share a clause, so testing the at most 3M pair occurrences suffices, using the exact change for each candidate. If a single improving flip is allowed it can be tested first. The bound is on candidates, not constant work per pair. The seven-clause example in §124 has energy 1−(1+x₀)(1+x₁)(1+x₂)/8. From the all-minus vertex every single and pair face is constant. Its entire gradient and Hessian vanish there, yet every positive diagonal displacement within the box improves by t³/8. All seven clauses use the *same* triple. Overlap is compatible with cancellation. The general three-coordinate expansion has eight terms. |
| Q20–23; JQ54, JQ55, JQ70, JQ74 | The face-rounding theorem gives an exact equivalence between changing at most r coordinates in the box to get below one and reaching a satisfying vertex in at most r flips. It applies to a face through a Boolean start for distinct-variable clauses. For an unrestricted number of moving coordinates on capTrap, write p=(1+x)/2 for each true-bit probability. Some point in the closed probability cube [0,r]^N has energy below one exactly when (G+1)(1−r)²<1. Thus even dense moves in a sufficiently small neighborhood fail for G≥1. Equality still blocks improvement. The Lean statement allows boundary coordinates. Under the strict inequality, r>0, and interpolating its witness by a sufficiently small positive amount toward the constant point r/2 puts every coordinate in (0,1) while preserving the strict energy inequality by continuity. This last strictly interior corollary is a written deduction. Geometry-based certificates and lower bounds for specified oracle algorithms need additional arguments. An exact move score on lifted monomials by itself supplies no Boolean consistency. Four parity triples on six variables can locally agree on every shared pair while their global parity constraints are inconsistent. |
| Q23–26; JQ81 | The repository already contains the clause monomial expansion and degree-three Taylor results. The actual Layer 40/41 source definitions, proposed penalties and theorem statements are unavailable. Specific constants and original declarations cannot be recovered from cited names alone. |
| Q43–44; JQ57, JQ59–60 | For distinct width-three clauses, every attained box minimum is zero on SAT instances and at least one on UNSAT instances. Hence any additive value estimate with absolute error strictly below 1/2 decides SAT by a threshold test. This is an ordinary decision reduction, not a lower bound separating P from NP. For the distinct problem of deciding whether an improving Boolean move exists with an input radius, see the reduction below. Håstad's satisfiable Max-E3-SAT gap concerns a fixed positive *fractional* improvement over 7/8, not the one-clause endgame. A uniform polynomial-time procedure reaching (1/8−δ)M on every satisfiable instance, with deterministic polynomial-cost rounding, would decide the promise gap for fixed δ>0. Existence of a good point alone gives no such procedure. [Håstad, Theorem 6.5](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/max3satl.pdf) |
| Q32–35; JQ62–68, JQ84, JQ87–89 | For an unconditional standard conclusion, the decision procedure must be uniform and polynomial in encoded input bits on a standard model or one with a proved polynomial simulation. Exact-real unit-cost steps, advice indexed by input size, and unproved convergence hypotheses leave separate obligations. Conditional milestones and refutations can be recorded without changing the final target. SAT's classical completeness and the formal machine bridge in this repository are distinct obligations. [Cook's problem statement](https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf) |
| JQ90 | The phase map preserves the existential SAT criterion. Stationarity is a different claim: the pullback of (1−x)/2 by x=cos θ has zero derivative at π, though every inward increase of x from −1 lowers the original objective. A general assertion that the lift preserves rest points does not follow. |
| Q8, Q11, Q13, Q27–31, Q33, Q36–40, Q42, Q45–52; remaining JQs | Literature searches, empirical campaigns, absent transmissions, team decisions and stronger open conjectures are not supplied as theorems by these results. In particular no Rust timing estimate, claim about zeta-zero statistics, Pfaffian identity in all dimensions, or TM2 cost certificate follows from the new proofs. |

## An explicit decision reduction for JQ57

Given an exact distinct-variable 3-CNF F, introduce a fresh switch z and replace each clause (a∨b∨c) by (¬z∨a∨y) and (¬y∨b∨c), with a fresh y for that clause. Force z by four clauses (z∨±u∨±v) using all four sign patterns on two fresh variables. At the all-false assignment exactly one forcing clause is violated and all split clauses hold. A strict improvement must satisfy the constructed formula. Its models have z true and project to models of F. Conversely, any model of F extends by taking y false when a is true and true otherwise. This linear-size transformation uses exact distinct-variable clauses and sets the radius to the number of output variables. A proposed improved assignment can be verified in polynomial time, giving NP-completeness for input radius. This written reduction does not establish hardness for logarithmic radius. At fixed radius k, direct enumeration takes polynomial time for each fixed k.

## Boundaries of the source audit

The live commit lookup for Sonnet's `b3d6b7f` returned 404 and the fetched refs contained no copy. The original Layer 38 sheet, its twenty exact statements and Sonnet's local Part B per-question ledger remain peer-reported. The source audit distinguishes independent Layer 38 consequences from the original theorem declarations. Section 124 verifies nonnegative determinant in arbitrary finite dimension, odd-dimensional vanishing, the four-dimensional Pfaffian square, and impossibility of a common return for two distinct log-prime frequencies on a circle of any positive circumference. No local commit was recreated under the peer’s hash. Layer 39 is Sheet 005 on main. [ASI_MATCH_AUDIT.tsv](ASI_MATCH_AUDIT.tsv) joins all 270 tagged occurrences in scope with ledger rows and indexes 90 numbered ASI answers. Each of 82 submitted theorem occurrences (70 distinct names) matches the canonical statement after whitespace and the Sheet 003 binder renames. The Part A mirror accounts for 12 duplicate statements. The match compares the submitted propositions, including their assumptions, with the checked Lean declarations. A theorem that assumes a time bound does not establish that bound for an algorithm. Rows Q41–90 list the tagged claim records in each answer’s source span wherever the peer’s dedicated row is absent. Jointly headed answers share that span. The index rebuild also restores the two fenced Lean blocks of the second, untagged Part A transmission and corrects the Sheet 005 paths. The twenty Layer 38 offers and Layer 40/41 should be compared with the exact transferred Git objects before claiming complete coverage.

## What remains in the ledger

These counts use the direct claim rows in the canonical ledger. The occurrence table also links the older Sheet 003 row series. Each B identifier appears once in its originating range, even when the other transmission repeats it.

| Claim range | Proved | Proved in refined form | Partly proved | Open | Refuted | Definition or receipt |
|---|---:|---:|---:|---:|---:|---:|
| Group A, B-001–087 | 40 | 15 | 12 | 11 | 0 | 9 |
| Group B, B-088–140 | 21 | 8 | 19 | 2 | 0 | 3 |
| Sheet 003, 073–101 | 15 | 2 | 6 | 0 | 0 | 6 |
| Sheet 005, 131–164 | 18 | 8 | 6 | 0 | 2 | 0 |

The two answer-group ranges still have 13 rows marked open. B-040/041 concern the flow cost model and its P–NP interface. B-052–055 concern barriers and GCT. B-057–059 concern the Cook–Levin machine tableau, resolution lower bounds, and random XORSAT shattering. B-077 concerns a scanning algorithm and its cost. B-086 concerns a cited threshold bound. B-094 concerns the proposed deflation and running time. B-095 concerns the formal approximation-gap reduction. Partial rows have additional outstanding hypotheses or claims listed in [the ledger](CLAIMS_LEDGER.md).

## Numbering of the relayed list

Fable's Q1–52 and Sonnet's JQ53–92 below are short descriptions of the existing questions. The labels differ from the ASI's own Q1–90 in the source audit.

| Peer ID | Existing question | Disposition |
|---|---|---|
| Q1 | Must a two-flip improve? | No, row 1830. |
| Q2 | Must it improve at degree three? | No, §§94 and 124. |
| Q3 | How large is a strict vertex drop? | At least one. |
| Q4 | Can the drop be bounded using the violation count? | A strict drop, if one exists, is at least one and hence at least V/M for M>0. Existence fails. |
| Q5 | Which clauses contribute to the mixed derivative? | Only shared clauses contribute. Their signed contributions can cancel. |
| Q6 | Must a search test every pair? | At a one-flip local minimum it suffices to test pairs sharing a clause. |
| Q7 | Does a three-coordinate expansion terminate? | Yes, the general identity has eight terms. |
| Q8 | Is a literature theorem needed for Q1 or Q3? | Explicit witnesses and the integer score decide both. |
| Q9 | Can a satisfiable formula have a two-flip minimum? | Yes, including at degree three. |
| Q10 | Can the escape radius grow? | Yes, linearly. |
| Q11 | How large are radii in the specified random ensembles? | The deterministic family does not determine these measurements. |
| Q12 | How does radius compare to solution distance? | First improving distance is at most solution distance, with equality at energy one. |
| Q13 | Does cluster shattering imply an interior barrier? | No such implication has been established here. |
| Q14 | What is the first escape radius for capTrap? | G+2 at the all-false vertex. |
| Q15 | Can every mixed pair coefficient vanish at a bad vertex? | Yes, the seven-clause example. |
| Q16 | Does that degeneracy force near-disjoint clauses? | No, all seven clauses can use the same triple. A full characterization remains open. |
| Q17 | Can derivative-based certificates always find local improvement? | A certificate demanding an improving pair everywhere is impossible. More general uses of derivatives remain open. |
| Q18 | How many strictly improving vertex steps can occur? | At most the initial violation count, hence at most M. This includes runs that stall. |
| Q19 | Is a lexicographic tie-break needed for that count? | Strict first-coordinate decrease suffices. Neutral moves require another argument. |
| Q20 | Can incidence geometry guide progress? | No general rule established. |
| Q21 | Can parity extraction certify escape at traps? | A violated parity consequence excludes the current assignment. It does not exhibit an improving neighbor. |
| Q22 | Is there a low-degree SoS refutation of every two-flip stall? | The universal plateau-free assertion has counterexamples. Degree bounds for other certificates remain open. |
| Q23 | Is a two-flip difference linear on lifted monomials? | For fixed flip set T and spins x, a monomial on S changes by the multiplier (−1)^|S∩T|−1. The score is linear in the monomial vector. Global realizability is a separate condition. |
| Q24 | Where is the Layer 40/41 block? | The primary source remains unavailable. |
| Q25 | What are the proposed penalty and δ terms? | Original definitions unavailable. |
| Q26 | What exponent gives uniform curvature escape? | Pair curvature can vanish. Any candidate bound needs a narrower domain. |
| Q27 | Is stalled-epoch telemetry available? | No such dataset was verified here. |
| Q28 | Is every relevant centroid guaranteed a nonzero Hessian entry? | The double-parity example rules out the universal assertion. The exact Layer 38 premises remain unavailable. |
| Q29 | What derives the forecast percentages? | No derivation was verified. |
| Q30 | Is the claimed Gröbner/Nullstellensatz bound a theorem? | No unconditional certificate for that bound was verified. |
| Q31 | Do more sheets exist? | No additional primary transmission is established here. |
| Q32–35 | Which model, tableau, statement and milestone count? | The project can record conditional results. An unconditional conclusion requires a standard polynomial-cost model or a verified simulation and a discharged mathematical premise. |
| Q36–38 | Physical build, refutation bookkeeping, deadline? | These are scope and scheduling decisions. Displayed claims and corrected statements can both be recorded. |
| Q39–40 | Which lower-bound route and continuous conductance bound? | No bound for the proposed dynamics or for general SAT algorithms established. |
| Q41 | Can all pairs have nonnegative change? | Yes, for satisfiable bounded-degree families. |
| Q42 | Is the proposed plethysm obstruction formalized? | No such formalization was verified here. |
| Q43 | Does additive approximation decide SAT? | Yes at absolute error strictly below one half for the distinct-clause box minimum. |
| Q44 | How do the fraction and decoding thresholds relate? | M/8 is the distinct-width-three centroid expectation. The integer threshold one permits exact decoding. |
| Q45–52 | Refutation milestones, token, hardware, agents, division of work, file structure, priorities? | GitLab main is accessible here. The canonical file remains the build target. No additional hardware or peer-local checkout has been established. |
| JQ53 | Which flip budgets fail on capTrap? | Every fixed budget, choosing G large enough. |
| JQ54 | Can an interior move from the trap lower energy below one? | The support-bounded criterion is exact. See the capTrap probability-radius calculation above for simultaneous displacements. |
| JQ55 | Is there a general polynomial-cost progress potential? | Open for rules allowed to read the formula and cross plateaus. |
| JQ56 | Does the trap persist at bounded occurrence? | Yes. |
| JQ57 | Is improving-move search hard when radius is an input? | Yes for unrestricted input radius by the written reduction. Fixed k permits enumeration, and the logarithmic regime is not settled by that reduction. |
| JQ58 | Is there an efficient restart schedule for all SAT inputs? | No worst-case hit probability was proved. |
| JQ59 | Would a fixed improvement over 7/8 on satisfiable exact 3-CNF decide SAT? | Yes for a uniform deterministic polynomial-time algorithm, by the satisfiable gap theorem discussed above. |
| JQ60 | Can the flow guarantee a better fraction? | The starting value M/8 is explicit. No better worst-case polynomial-time algorithm was derived. |
| JQ61 | Can the last violation obstruct local progress? | Yes, at energy one. |
| JQ62–65 | Machine model, conditional milestones, lower-bound scope, acceptable hypotheses? | Distinguish the project's reporting conventions from an unconditional result about standard P and NP. |
| JQ66–68 | Verifier model, small instruction set, other reductions? | The verifier-to-SAT bridge still needs a polynomial-size computation encoding. Additional Karp reductions are unnecessary for the implication from a uniform polynomial 3-SAT decider. |
| JQ69 | Is there a general even-dimensional Pfaffian-square proof here? | Open. Determinant sign and low-dimensional formulas are weaker statements. |
| JQ70–72 | Oracle query bounds, resolution bounds, shattering? | None of the local obstructions transfers automatically to these algorithm classes or distributions. |
| JQ73 | What universal tick exponent works? | No such bound was verified. |
| JQ74 | Is a feasible pair escape generic? | Strict interior sparse descent of order at most three and a size-independent quantitative pair bound have different hypotheses. The latter does not follow. |
| JQ75 | Does weighting repair the interior gap? | Existing bounded-weight counterexamples constrain that route. The question for other weighting schedules remains open. |
| JQ76 | What happens on inconsistent XOR pivots? | Inconsistency of an explicitly given binary linear system is decidable by elimination. The peer-specific reconstruction theorem still needs its original statement for an exact match. |
| JQ77 | What is the distance after preparing guards? | Exactly G+2−s for s prepared guards. |
| JQ78–79 | What do planted, random and centroid sweeps show? | Existing deterministic checks provide no population estimates for these experiments. |
| JQ80–83 | GitLab access, missing block, merge and section allocations? | Main is writable from this checkout. The peer commit must first be transferred from a checkout that contains it. Section 124 avoids the reported reservations. |
| JQ84 | Is a standard-model super-polynomial SAT lower bound proved? | None established. |
| JQ85–86 | Is there a precise interior keystone or common formulation of every route? | No verified uniform bound for a specified complete algorithm. |
| JQ87 | Which ledger rows decide the classical problem? | A model bridge supplies an implication. An algorithm with a uniform polynomial bound, or a lower bound over the entire model, would supply the decisive premise. |
| JQ88–89 | Are advice, word size, and precision accounted for? | These are obligations for any affirmative algorithm. Several source claims assume cost or precision bounds. |
| JQ90 | Does the circle lift preserve stationary behavior? | It preserves the existential decision criterion. An explicit cosine pullback has a stationary point at the wrong wall. |
| JQ91–92 | Replace the failed route? Assign an interior credence? | The vertex claim is refuted in the ledger. A probability estimate would not discharge the interior claim. |

The two additions to this list are [JQ93 and JQ94](QUESTIONS_CODEX_JQ93_ONWARD.md).
