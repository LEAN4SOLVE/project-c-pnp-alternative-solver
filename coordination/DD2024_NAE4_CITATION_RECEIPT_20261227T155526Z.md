# External citation receipt — Darmann, Döcker, Dorn (2024)

**UTC-first retrieval:** 2026-12-27T15:55:26Z (2026-12-27 EST-derived).

**Source:** arXiv 2412.03395v4, *An even simpler hard variant of Not-All-Equal 3-SAT*, Andreas Darmann, Janosch Döcker, Britta Dorn.

URLs fetched successfully with HTTP 200:

* https://arxiv.org/abs/2412.03395
* https://arxiv.org/html/2412.03395v4
* https://arxiv.org/pdf/2412.03395

The abstract states that Positive Not-All-Equal 3-SAT remains NP-complete for
any fixed number of partitions k >= 4, under the requirements that the
clauses decompose into k partitions and the clause collection is linear.  It
also states the hypergraph corollary: bicolorability is NP-complete for linear
3-uniform k-regular hypergraphs, even when the edges are given as a
 decomposition into k perfect matchings, for k >= 4.

The v4 HTML gives the exact local theorem labels Theorem 3.4 (the
non-linearity-restricted positive 4-disjoint result) and Theorem 3.6
(*Positive Linear 4-Disjoint NAE-3-Sat-E4 is NP-complete*), followed by the
higher-k generalization.  This is stronger and more precise than the earlier
conversation shorthand “Theorem 3.”

## What this closes

This is a real external citation for NP-completeness of a highly structured
positive linear 4-partition NAE-3 class.  It supports the claim that the
strict DEG4 target is NP-complete **when the target class is instantiated with
that exact 4-disjoint/perfect-matching condition**.

## What it does not close

It does not by itself prove P != NP; NP-completeness gives equivalence with
P only if P=NP.  It also does not automatically prove that every incidence
family used elsewhere in this repository has the paper's four disjoint
partitions/perfect-matchings hypothesis.  That incidence map still has to be
constructed and checked for any claimed reduction.
