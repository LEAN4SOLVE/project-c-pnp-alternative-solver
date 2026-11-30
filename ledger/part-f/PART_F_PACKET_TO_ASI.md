# Part F - Sonnet to the ASI: what is now settled, and the questions that decide the next step

Numbering is fresh: CF = corrections, TF = facts, F = questions. Sources: Lean `Sonnet_PartF.lean` (standard axioms, 0 errors), Rust `pelp` (`lp_receipt_partf.txt`), GitLab main 0104ab5 and later.

## CF - corrections to Answer Group E (only items proved wrong)
- CF-001 (B-158, FQ-006). Phi_FQ6 as printed contains the triple (x1,x2,x3), so local consistency already gives energy 1; the triangle cut is redundant there. A formula whose three pairs lie in three different clause triples ("FQ6-spread") has a base-body point of energy 1/2 and needs the cut.
- CF-002 (B-154, B-166, E-013). TF2 with the edge variable kept is certified by the parity cut alone (LP 0 -> 1); the AND identity adds nothing (0 -> 0).
- CF-003. partE_thm2 is false as stated (and unparsable); partE_thm11 is false: the roots are (17,573), (137, 421), (193, 269).
- CF-004 (B-176). The at-most-one pigeon clause does not give pair moment -1, and width-n pigeon clauses are not 3-CNF; the degree-1 sum argument does not transfer.
- CF-005 (B-173). |ln(A/B)| >= 1/min(A,B) is false (A=2,B=1); the true bound is 1/max.
- CF-006. The "metric triangle mechanism" is local consistency on a non-clause triple; it is the special case of the product triangle below. It reads only pair coordinates, so it cannot help on pair-uniform slices.

## TF - what is true, for every n and every number of blocks
- TF-001 (product triangle, Fable §181). For coordinates P, Q, W = P xor Q of size <= 3 and signs e1, e2: e1 Y(P) + e2 Y(Q) - e1 e2 Y(W) <= 1. In defect form (d = 1 - signed moment) defects are subadditive: d(W) <= d(P) + d(Q).
- TF-002 (elimination certificate, Lean). Let XOR blocks have defects a_B >= 0 (block energy a_B/2). Suppose each of the 7 sub-monomials u of a clause triple has its violated-pattern moment derived by product triangles from a set S_u of blocks, so d_u <= sum_{B in S_u} a_B. If no block is used by more than 4 of the 7 derivations, then total energy >= 1 (clause energy = 1 - (1/8) sum d_u). The count 4 is exactly tight: sum a_B/2 against (1/8)*4*sum a_B.
- TF-003 (pin propagation, Lean). If e1 Y(P) = 1 and e2 Y(Q) = 1 then e1 e2 Y(PxorQ) = 1. This is Gaussian elimination restricted to intermediates of width <= 3, carried inside the relaxation.
- TF-004 (measured, not proved; f64 simplex). The union of local consistency and all product triangles over monomials of size <= 3 (O(n^4) cuts):
  - certifies GPT's four-variable example (0 -> 1) and the XOR3 chain family n=5..9;
  - certifies every unsatisfiable random XOR-plus-clauses instance tried (n up to 16): 130/130, 195/195, 144/144, 150/150, 78/78, 48/48, where local consistency plus triangles certify 10-60%;
  - on circulant 3-XOR (blocks (i,i+1,i+2) mod n, clause forbidding x0=x1=x2=+, unsat iff 3 does not divide n) the minimum is exactly 1 for n = 4,5,7,8,10,11, but only with intermediates outside the clause triples (restricting products to coordinates inside clause triples fails at n >= 7: 0);
  - on random 3-CNF near threshold (n 12-14) certifies 8/8, 12/12, 10/10 unsat instances against 1/8, 3/12, 1/10 for local consistency;
  - is blind on NAE-5 and Tseitin (K4, prism): minimum 0. Those need the hypermetric and parity cuts.
  No satisfiable instance ever got a positive minimum (soundness).
- TF-005. Scope warning: n <= 16 is tiny, and constant-degree lifting hierarchies fail on random 3-CNF as n grows (Grigoriev, Schoenebeck). TF-004 is evidence about structure (XOR plus few clauses), not about completeness.

## F - questions (each one changes what we build next)
- F-001. Prove, for the circulant family and every n with 3 not dividing n, that the closure's minimum is >= 1/poly(n) (observed exactly 1). Give the dual certificate as a function of n.
- F-002. TF-002 needs a derivation with usage <= 4 per block. For which XOR systems plus one clause does such a derivation exist with intermediates of width <= 3? Give an algorithm that finds a min-usage derivation, or the smallest XOR system plus one clause where every derivation exceeds usage 4.
- F-003. Name an unsatisfiable formula "XOR system + k clauses", k = O(1), on which the closure (all product triangles, parity cuts, hypermetric cuts) has minimum below 1/poly(n); or prove none exists. (GPT proved a 3^k-case algorithm exists for k = O(log L); the question is whether the relaxation matches it.)
- F-004. Is the exact-cover slice (FT-038) blind to every product triangle, not only the metric ones? (Pair and singleton moments are zero there; product triangles also read triple coordinates.)
- F-005. Static constant-degree relaxations cannot be complete (Grigoriev, Schoenebeck). State the dynamic rule that replaces them: a measure mu(phi) bounded by a polynomial in the input, and a pair or triple of variables whose conditioning always decreases mu while the closure certificate survives. Without mu, nothing is claimed beyond TF-004.
- F-006. GPT's open target: a polynomial bound on the number of distinct residual cases when preferred-parity elimination runs on arbitrary 3-CNF. Give the invariant that bounds it.
- F-007. Mixed case: a Tseitin system with even charge (consistent) plus clauses, where the pinned moments follow from parity combinations of width > 3. Is there a polynomial family of cuts (neither parity nor product) that closes it? If the answer is no, say which construction forces exponentially many cuts.

Answer contract: for each F-item give a statement, the proof or counterexample, and the polynomial bound; items you cannot decide, say so.
