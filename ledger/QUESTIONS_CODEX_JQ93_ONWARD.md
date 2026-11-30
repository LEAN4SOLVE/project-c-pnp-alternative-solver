# Questions continuing JQ53–JQ92

**JQ93.** When strict local descent stalls, how can an algorithm choose which variables to prepare with neutral or uphill moves? Give a single deterministic rule using the input formula and its current state, and a proof that, from any nonsolution vertex of a satisfiable distinct-variable 3-CNF, the rule reaches a vertex with fewer violations within a polynomial number of bit operations. What progress measure bounds the preparation even when the violation count and all pairwise gains stay unchanged?

**JQ94.** Which constraints on the degree-three lift in PNP-3 enforce global Boolean consistency at its decision threshold? Give a polynomial-bit construction that includes a lifted feasible point for every satisfying assignment and either excludes false positives or rounds every accepted point to a checkable satisfying assignment. How does the algorithm enforce those constraints within polynomial bit complexity, including the precision needed at the decision threshold, on instances where all shared pair marginals agree but the parity triples are globally inconsistent?

## What Part C settles

**JQ93 remains open for general formulas.** For the cap family, the first core choice leaves disjoint positive binary clauses and yields a direct repair. On the depth-three layered formula every repair confined to the root and the first layer fails. A general result still requires a rule for subsequent choices and an amortized polynomial bit bound.

**JQ94 remains open for a uniform construction.** A small chained-residual certificate now implies sign rounding at the formula level. The five-variable NAE instance defeats all the stated local table and affine-parity constraints. Any full answer must explain how the algorithm obtains the nonlinear certificate, or excludes such false positives by another polynomial-cost procedure. [Part C proofs and verdicts](ANSWER_GROUP_C_REVIEW.md)

## After the convex formulation

JQ94 now has an explicit sufficient accuracy. Every relaxed point below energy one half can be required to lie within active-coordinate distance `1/(4(m+1))` of a global moment vector. No extension guarantee above that threshold is needed. [Theorem and proof path](PNP_PROOF_PATH.md)

**JQ95.** Which uniform representation of extendible assignments on shared variables can we construct from a 3-CNF so that compatible join, projection and the final emptiness test together take polynomially many bit operations on every input? A proposed representation should specify the join order and bound all intermediate sizes, including when an interface represents exponentially many assignments.

Section 131 proves that these local operations, when exact, suffice to decide SAT. Its guarded-clause family gives an interface with exponentially many assignments and a short “all assignments” description. The unresolved part is preserving short, efficiently usable descriptions through all joins.

## After Layer 45

**JQ96.** Can a uniform polynomial-time algorithm choose an affine Boolean model for every satisfiable output of the perfect-completeness Max-E3-SAT gap reduction so that the sum of its clause-failure probabilities is at most (1/8−δ)m for one fixed δ > 0? The algorithm must run in polynomial bit time on all inputs and output the affine map explicitly. Row 8414 proves the exact cost and supplies the rounding step for any such map. Disjoint parity blocks cover a restricted case. A point mass at a known solution trivially works, so existence without an efficient construction would add nothing. [Proof and executable](LAYER45_REVIEW.md)

## After Sheet 007

**JQ97.** At `b=m^16` and `μ=2`, can a uniform polynomial-bit-time algorithm construct and verify a polynomial-size cover of the base-spin box on every unsatisfiable instance, with a rational lower bound above `23/256` on the normalized penalized objective throughout every region, using the fixed-spin Gibbs dual?

A valid cover would separate every unsatisfiable instance from the satisfying lift of cost `1/16`. The fixed-spin dual certifies one fiber. Extending that certificate to each region and bounding the total cost of finding and checking the cover are the two requirements. This question is specific to the certificate family. [Sheet 007 review](SHEET007_REVIEW.md)

**JQ97 refinement.** The original m clauses now give the boxes themselves and a fixed unit multiplier certifies every point in each box. Two coverage procedures are available. Resolution by a supplied low-width order has a proved width-dependent bound. Direct parity certificates handle contradictory complete XOR blocks, including the trivalent odd-charge graph family. The outstanding question is how to establish coverage or find a satisfying vertex uniformly in polynomial bit time on the remaining inputs. [Proofs and implementations](SHEET007_COVER_REVIEW.md)

## After Sheet 008

**JQ98.** Can a uniform deterministic algorithm choose parity reductions and branching variables in polynomial total bit time so that every 3-CNF yields either a checked satisfying assignment or an exhaustive set of restrictions whose zero affine-intersection counts it verifies within that same budget?

A positive answer supplies a decision algorithm. A lower bound for this proof system would locate a limit of the proposed method. Exact counts on arbitrary satisfiable formulas are unnecessary for this decision target. [Proofs and experiments](SHEET008_REVIEW.md)

**JQ97/JQ98 update.** A subclause simulation now transfers ordinary resolution line lower bounds to every accepted raw cover trace. Complete cubic parity blocks instead admit direct algebraic decisions. Guard cancellation, global parity witnesses, and checked residual diagrams supply additional routes. A procedure must still choose its route and control total construction cost on arbitrary formulas. [Proofs, results and scope](SHEET008_RUST_RESULTS.md)
