# Part I (Sonnet, Message 46): residual size versus LP value, and the technique map

## I-1 (Lean, all N, `residual_energy_bound`, `clause_gap`)
For a strict 3-CNF with M clauses and any moment point whose Segre residuals (pair: p - a a'; triple: p123 - a0 a1 a2) are all at most eps in absolute value, some Boolean assignment has violation count at most (moment energy) + M eps / 2. Per clause the loss is (1/8)(3 eps + eps) = eps/2. Consequence: if the formula is unsatisfiable (optimum >= 1), every such point has energy >= 1 - M eps / 2, so residual smallness certifies unsatisfiability only when eps < 2/M (and gives the margin 1/4 for eps <= 3/(2M)).

## I-2 (Lean; tightness, `family_point`, `deficiency_exceeds_basin`, `G17_unsat`)
For the 4-variable, 17-clause formula G17 (optimum 1): the body point with mass 1-s on +++ and s/3 on each of +--, -+-, --+ on all four triples is a consistent local table (all singletons and pairs equal 1-4s/3; every triple moment is 1), costs 0 on the parity blocks and 1-s on the clause, and has all residuals <= 4s. With t disjoint copies (M = 17t, optimum t, cross-copy residuals 0) the deficiency is t s = eps M / 68. At eps = 1/32 the deficiency is t/128, which exceeds 1/8 for t >= 17 (M >= 289). So a hypothesis of the form 'every residual below the constant 1/32' cannot give 'within 1/8 of the Boolean optimum' for large M; the precision needed is eps = O(1/M).
Scope: this is about arbitrary body points with small residuals. Whether the LP optimum itself can have small residuals and a large gap is untested (row 10937 as worded is ambiguous between the two).

## Independent check of Fable's row 10940 arithmetic
at eps = 1/32: 1/1024 + 3/32 + 1/32 = 129/1024 > 128/1024 = 1/8; at eps = 1/33: 1/1089 + 4/33 = 0.12213 < 1/8. Confirmed (hand arithmetic; Fable's Lean theorem is the record).

## Technique map: what a genuine P = NP route must contain
1. Output type. Any polynomial-time SAT algorithm gives NP = coNP, hence a polynomial-size propositional proof system for UNSAT (the run itself). Exponential lower bounds are known for resolution, cutting planes, bounded-depth Frege, polynomial calculus and constant-degree Sherali-Adams / Lasserre / sum-of-squares on random 3-CNF; no lower bound is known for Frege or extended Frege. Every static relaxation in this repository sits inside the sum-of-squares family at constant degree, so it is closed off asymptotically; the closure measurements (n <= 16) say nothing about that.
2. Non-black-box. Oracles exist making P = NP and P != NP (Baker-Gill-Solovay), so any argument must use the clause structure. The relaxations do. Separately, natural-proofs and algebrization barriers constrain proofs of P != NP and of lower bounds, and do not directly constrain an algorithm.
3. Structure theory needed on 3-CNF: (a) a decomposition rule with a provable polynomial total cost (Fable's s186 shows no search order does it, so it must be structural); (b) a mechanism that brings back wide parity AND OR-clauses together (Part G: product triangles blind on separated parity blocks; Part H: the Regime-A product measure is the scalar box); (c) a quantitative interface between the two worlds: precision eps = O(1/M) at the moment level (I-1, I-2).
4. Gate scoreboard (the only honest 'percent of the way'): G1 proved inverse-polynomial margin on random 3-CNF above threshold; G2 polynomial rule splitting arbitrary 3-CNF into logarithmic control-rank pieces; G3 a mechanism outside resolution / cutting planes / Res(lin) / bounded-degree SoS. Gates passed: 0 of 3.

## Estimate
About 0.1% (my range 0.02-0.5%) that this route ends in a verified polynomial-time SAT algorithm. Advancement checkpoints that would change it are G1 (to about 15%), G2 (to about 35%), G3 (the real gate); none moved this turn.
