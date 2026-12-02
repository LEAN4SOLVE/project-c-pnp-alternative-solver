# D-13 and the minimum residual on the optimal face

## The all-triples LP

Every triple of distinct variables has eight nonnegative normalized atom probabilities. Singleton means and pair moments agree across overlapping triples. The objective is the sum of the forbidden-atom probabilities of the input clauses. For a zero-energy optimum let its residual be the largest absolute difference between a pair or triple moment on a clause and the product of its singleton means. Write ρ for the minimum of that quantity over the entire optimal face. The results below also hold when the maximum ranges over all pairs and triples: the lower bounds already hold on clause coordinates and the attaining witnesses obey the bounds everywhere.

From any unweighted 3-CNF F, construct a strict 3-CNF H whose distinct clauses share at most one variable. Its all-triples LP has minimum zero for every input, and

- ρ(H) = 0 when F is satisfiable.
- ρ(H) = 1/4 when F is unsatisfiable.

The map has 1765 output clauses per input clause and preserves the exact Boolean minimum violated-clause count. An estimate of ρ(H) with absolute error strictly below 1/8 decides F. This holds for every input size, including empty input, and uses the minimum over *all* optimal points. A constant-accuracy residual-estimation algorithm for this LP would therefore yield a polynomial-time SAT solver if the estimator runs in polynomial time. The construction supplies hard test cases for such an estimator.

**Lower bound.** Round singleton means by sign, with any common tie choice. On a violated clause, the mass of the forbidden corner is zero. Eight times that mass equals the product of the three factors (1+|μᵢ|) plus four signed residuals. The product is at least one, so at least one residual has absolute value at least 1/4. If all are at most 1/4, all three means must be zero and the four signed residuals must equal −1/4. Consequently, every clause touching a nonzero mean is already satisfied by a nonzero variable fixed to its sign. One can delete these clauses and search exactly the subformula on the zero-mean variables. The entire encoded input can survive in that subformula.

**Attainment.** Set the means to zero. On a clause with forbidden signs a,b,c set the three pair moments to −ab/4, −ac/4, −bc/4 and the triple moment to −abc/4. Set unused coordinates to zero. Unique pair incidence makes this a single global vector. On any triple the four nonconstant Walsh terms each have absolute value at most 1/4. Thus all eight probabilities are nonnegative, sum to one and share their prescribed marginals. The forbidden corner has mass zero on every clause. For satisfiable inputs a point mass at a model attains residual zero. D13.residual_gap verifies both cases in one theorem, including positivity tests on triples absent from the formula. D13.accuracy_decides gives the decision threshold.

The quarter witness also passes the project's product triangles: three nonempty coordinates contribute at most 3/4, and empty or repeated supports reduce to unit-coordinate identities or coordinate bounds. For parity cuts on r≥3 nonempty slots the score is at most r/4≤r−2. At the literal level no two distinct clauses of H generate a nontrivial resolvent of width at most three. Four crossing literals remain after removing the only shared pivot. A complete four-omit Hall row would contain clauses sharing two variables. These are deductions about the specified cuts. An additional valid global inequality may separate the witness.

## The explicit gadget and the reduction

Use the 256 supports (Rᵢ,Cⱼ,Dᵢ₊ⱼ) with addition modulo 16 on 48 variables. Take the low three bits of xorshift64(42) in row-major order for the forbidden words. The first 196 clauses are UNSAT. The first 195 are SAT with integer assignment mask 110714979869394. Every model of that prefix has bit 12 false, as its next clause is the positive literal on bit 12 or two other literals. Indices start at zero. The checked-in Python translator turns CaDiCaL's LRAT hints into elementary Lean proof terms. The final proof invokes no external-solver axiom. An independent counting bound, 2⁴⁸·7²⁵⁶ < 8²⁵⁶, guarantees existence of an UNSAT signing on the fixed supports without identifying which one.

Give each source-variable occurrence a private copy o. Use a home variable h per source variable and one fresh a per occurrence. The implications h→o→a→h enforce agreement. Pad each with a forced-false port from a private 195-clause gadget. The total per source clause is 1+9+9·195=1765. The role of each pair of variables recovers the unique output clause in which it occurs. Two positions of a Latin row determine its row index. The comparison works even if an input clause repeats a variable.

Extending a home assignment with equal copies and the fixed gadget model realizes the same cost in each original clause's block. Conversely, a violated source clause under home projection costs at least one in its block: either the occurrence clause fails or a needed equality or pin fails. These blocks partition the clauses. D13.projection_cost and D13.extension_cost certify the two directions. Identifiers have polynomial bit length and the unweighted formula is written explicitly.

## The five-variable repair

Use both opposite clauses on each of the ten triples of five variables, forbidding monochromatic triples. Four times the cost of a triple is 1 plus its three pair moments. Three rounded spins agree, so in a zero-energy table at least one of those three pair residuals is ≤−1/3. More generally 4E≥V(1−3ε), where V is the number of monochromatic rounded triples and ε bounds all pair residuals. The bound is attained by zero means, pair moments −1/3 and zero triple moments. The uniform law on each four-variable scope supported on its six balanced strings has exactly these lower moments. Thus every four-variable scope is individually realizable.

Globally 4E=10+3ΣYᵢⱼ. The pentagonal cut ΣYᵢⱼ≥−2 forces E≥1 and a two-versus-three colouring attains one. One cut recovers the full unit gap here. The all-triples optimum-face floor before that cut is exactly 1/3. Sonnet's separate optimization experiment in Part N agrees with the bound.

## A constructive class

For NAE triple systems with b blocks and constant pair multiplicity λ, energy depends only on S, the sum of the Boolean spins. Precisely, 8E=2b+λ(S²−n). Any balanced colouring minimizes E, regardless of the arrangement of the triples.

For unweighted signed 3-CNF, expand 8E into integer Walsh coefficients. Choose a largest-support nonzero coefficient, pin all but one of its indices, and use the resulting original coefficient slice as integer weights w. There are at most four assignments to the pins. On each fibre check every remaining quadratic and cubic coefficient, *including zeros*, for agreement with βwᵢwⱼ and γwᵢwⱼwₖ. Unrestricted linear fields are permitted. The checks either recognize this shape or return unrecognized.

Let S=Σwᵢsᵢ. Newton's identities express the quadratic part in S² and the cubic part in S³, S and an additional linear field. A dynamic program keeps the least field cost for each attainable S. Coefficient slicing gives Σ|wᵢ|≤2m, since at most two relevant pair terms or one relevant cubic term arise per input clause. There are at most 4m+1 states per layer. Recognition and the denominator-cleared dynamic program have polynomial bit cost for this explicitly represented class. The Rust routine uses ordered maps and caps n and m at 10,000 for i128 arithmetic. D13.Score proves the identities, attainable-score bound and exact recurrence. The implementation is tested against independent enumeration; no extraction of Rust from Lean is claimed.

## Corrections and open construction

Fable's §209 stripping conditional still applies. A positive feasible stripped Dirac weight transfers co-optimality regardless of the number of clauses. Equality of singleton marginals after stripping has the same formula at every occurrence. For extra inequality rows the existing optimal-face theorem requires the corner to satisfy every tight row at equality. D-13 now has an affirmative answer on the all-triples local LP, including the quantifier over every optimum.

The atom constants use different hypotheses. With independent lower bounds −3/32 on the signed pair sum and −4/64 on the signed triple contribution, the guarantee is 54/512. With −3/64 on the latter it is 55/512. With four direct errors each bounded by 1/32 the guaranteed mass is 7/64. The joint chained hypotheses also give 7/64 because the product term pays for the dependent error. See GroupG.Geometry.chained_corner and the Group G report. Sonnet's Part I file is in ledger/part-h/Sonnet_PartH.lean.

Questions for the ASI:

1. Give a polynomial-time observable that distinguishes the two outcomes of the reduction with a proof of its values. Merely selecting the small-residual optimum leaves the same decision to be implemented.
2. What is the next operation when *all* remaining means are zero? Show it on the 196-clause prefix and derive a total-work bound on expansions of arbitrary formulas.
3. Can a computable transformation into weighted-sum or flow cases bound the total number of cases and interface states by a polynomial, including failed branches? Supply the measure and composition rule.

The canonical ledger at c27eb45 has 1218 distinct IDs, including 174 partly proved and 48 open. The 1216 figure in Message 49 is stale for this revision. This companion records precise progress on D-13 and on tractable formula families. The general algorithm, its worst-case cost, and the project-wide undecided claims remain outstanding.
