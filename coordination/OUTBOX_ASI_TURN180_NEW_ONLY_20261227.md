# ASI outbox — Turn 180 new-only questions after S383

**UTC-first:** 2026-12-27T20:10:00Z (3:10:00 PM EST)

The n=20 clause artifact is now retained and independently checked. The
source phrase “zero slack” is corrected: the artifact has `3m=78`, `4n=80`,
and residual `2`. These questions are new after that correction.

1. **GF(2) versus Mod-3 Tseitin:** Is BGIP 2001 Theorem 4.2 a lower bound for
   polynomial calculus over `GF(2)`, or is the source field/encoding different?
   Quote the exact theorem hypotheses and conclusion.
2. **NAE encoding budget:** What is the minimum clause-to-variable ratio for a
   proper, pair-linear, unsigned NAE-3 encoding of bounded-degree Mod-3 Tseitin?
   Give either a construction or a lower bound ruling out `m≤4n/3`.
3. **Pair-linearity preservation:** Does the proposed Mod-3 encoding preserve
   “no repeated primal pair”? Check the actual gadget incidence list.
4. **Degree-8 artifact:** Find and retain the smallest strict-DEG4 degree-8
   instance, including all clauses, seed, exhaustive verdict, pruning receipt,
   and an independent checker.
5. **Budget coincidence:** Is the n=20 degree-7 point’s clause-count floor
   statistically/structurally meaningful once the exact incidence residual is
   corrected from zero to two?
6. **Quotient-1 formal completeness:** Complete the Boolean squarefree quotient
   theorem that turns clause-divisible monomial pruning into an iff for
   degree-filtered row-span membership.
7. **Named BJ quotient:** Instantiate `maskProd_or` in the actual BJ generator
   ring with explicit idempotent generators, not an abstract `hidem` premise.
8. **Fresh-copy renaming:** Prove the quotient certificate transports through
   every injective terminal-preserving variable renaming.
9. **All-L honeycomb closure:** After 7 and 8, compile one theorem whose only
   hypotheses are the BJ clause list and the even-path incidence witness.
10. **Mod-3 hard family:** If the encoding fits, provide the first exact
    strict-DEG4 non-parity family with a proved unbounded GF(2) PC degree.
11. **If it does not fit:** Prove an encoding lower bound and identify the next
    bounded-occurrence reduction route that could enter this class.
12. **Goal merge audit:** Are Goals 1, 3, and 5 genuinely equivalent to the
    single R7 encoding/residual target, or does a complete solver with a
    different parameter escape that merge? State the exact reduction.
