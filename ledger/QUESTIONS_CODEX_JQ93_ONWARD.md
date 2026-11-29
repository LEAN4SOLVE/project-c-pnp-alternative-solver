# Questions continuing JQ53–JQ92

**JQ93.** When strict local descent stalls, how can an algorithm choose which variables to prepare with neutral or uphill moves? Give a single deterministic rule using the input formula and its current state, and a proof that, from any nonsolution vertex of a satisfiable distinct-variable 3-CNF, the rule reaches a vertex with fewer violations within a polynomial number of bit operations. What progress measure bounds the preparation even when the violation count and all pairwise gains stay unchanged?

**JQ94.** Which constraints on the degree-three lift in PNP-3 enforce global Boolean consistency at its decision threshold? Give a polynomial-bit construction that includes a lifted feasible point for every satisfying assignment and either excludes false positives or rounds every accepted point to a checkable satisfying assignment. How does the algorithm enforce those constraints within polynomial bit complexity, including the precision needed at the decision threshold, on instances where all shared pair marginals agree but the parity triples are globally inconsistent?

## What Part C settles

**JQ93 remains open for general formulas.** For the cap family, the first core choice leaves disjoint positive binary clauses and yields a direct repair. On the depth-three layered formula every repair confined to the root and the first layer fails. A general result still requires a rule for subsequent choices and an amortized polynomial bit bound.

**JQ94 remains open for a uniform construction.** A small chained-residual certificate now implies sign rounding at the formula level. The five-variable NAE instance defeats all the stated local table and affine-parity constraints. Any full answer must explain how the algorithm obtains the nonlinear certificate, or excludes such false positives by another polynomial-cost procedure. [Part C proofs and verdicts](ANSWER_GROUP_C_REVIEW.md)
