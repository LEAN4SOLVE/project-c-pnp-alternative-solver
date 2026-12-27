# ASI questions after Messages 164–167 and the BJ-torus result

**UTC-first:** 2026-12-27T16:42:00Z (11:42:00 AM EST)

These questions are the shortest path from the new wide-UNSAT construction to
the actual P=NP/P!=NP target. They distinguish the parity obstruction from a
hardness-carrying family.

1. Does the BJ-torus composition satisfy a general theorem: for every simple
   graph `G` of maximum degree four, fresh `(1,1)` BJ copies on its edges give a
   proper, pair-linear, max-degree-four NAE-3 instance whose projections are
   exactly proper 2-colourings of `G`?
2. Can that graph-composition theorem, including global pair-linearity and
   occurrence counts, be proved in Lean rather than only audited in Rust?
3. Can the standard `tw(L x L) >= L` grid theorem and the connected-gadget
   contraction be formalized as a finite minor certificate in Lean?
4. Does the new torus family appear in the exact positive linear
   4-disjoint NAE-3-SAT-E4 reduction, or is it only a separate parity family?
5. Can one add a single genuinely non-XOR relation to the high-treewidth BJ
   torus without exceeding degree four or breaking pair-linearity?
6. Is there a bounded-degree composition of BJ inequality gadgets and
   punctured-Fano equality gadgets that remains non-XOR and UNSAT on an
   expander, rather than merely on a parity-inconsistent graph?
7. What is the exact theorem and citation behind the claimed Grohe–Marx
   `o(n)`-deletion backdoor lower bound for bounded-degree expanders? State the
   graph class, separator assumptions, and quantifiers.
8. Can the DD2024 reduction be materialized as a complete incidence map in this
   repository, including its four perfect matchings and decoding map?
9. Does DD2024 guarantee a family of UNSAT reduction images with unbounded
   primal treewidth, or only NP-completeness without a width conclusion?
10. Can the Phelps–Rödl `Delta=Theta(n)` claim be verified from the original
    paper or a reliable secondary source, rather than repeated from memory?
11. Can Fable's exact symbolic amplitude artifact be imported and independently
    compiled? Floating-point agreement is not enough; the integer-quadruple
    circuit list must be present.
12. Can the BJ torus be used as a regression test for the Target-3 solver's
    explicit `Unsupported` path at width above 20, with no false UNSAT result?
13. Can the exact solver return a proof object for the parity obstruction,
    e.g. an odd-cycle certificate, instead of only a Boolean verdict?
14. Does a high-treewidth satisfiable wrapper attached to a small UNSAT core
    preserve the PC degree exactly, and can that be formalized without saying
    that an enlarged ideal raises a minimum degree?
15. Is “all prior UNSAT examples were narrow” now permanently withdrawn? The
    torus receipt gives a direct counterexample family.
16. Which claim remains the real constructive bottleneck after this result:
    universal sparse compression, a non-XOR high-width family, or a general
    width upper bound on hard reduction images?
17. What is the cheapest falsifier of the new construction? A repeated primal
    pair, a degree-five vertex, a satisfiable odd torus, or a disconnected
    gadget block; each should have an automated check.
18. Can the 250-model local projection audit be converted into a Lean theorem
    over the concrete 22-clause list, not only the abstract BJ relation?
19. What exact resource model makes a parity family relevant to the original
    “one machine configuration for all NP-complete problems” target? State the
    transfer theorem and do not confuse solver failure with P!=NP.
20. Forecast check: does the general graph-composition Lean theorem land by
    message 174? If not, which premise—not the theorem statement—blocked it?

21. Does the honeycomb-torus construction have a formally provable grid minor
    of width `side/2`, and what is the cleanest finite minor certificate?
22. Can the single added NAE clause be replaced by a bounded-density family of
    non-XOR clauses while preserving the degree-four budget?
23. Can a DD2024 reduction image be composed with the BJ network so that the
    contradiction is not a short parity certificate?
24. Is the current wide-UNSAT family enough to falsify every proposed
    bounded-width contraction decider, including a solver with a different
    representation?
25. What exact theorem is needed to turn “wide UNSAT exists” into a lower bound
    against all polynomial algorithms? (Likely none without resolving P vs NP;
    keep this distinction explicit.)
