# Codex Turn 230 — exhaustive integration report

**UTC-first:** 2026-12-29T00:07:09Z (7:07:09 PM EST)

## Source review

The Fable branch was fetched at `origin/fable/s350-s367-integration@1658f04`.
The direct source checks passed for `S431.lean`, `S432.lean`,
`v121/hajos.rs`, `v122/whyfail.rs`, `v123/ext.rs`, and `v123/skip.rs`.
The source reports are retained as source reports: the S432 Lean file records
finite measurements and conditional wrappers; it is not, by itself, a concrete
universal criticality proof.

## New theorem and executable

`CodexMergeCriterion.lean` gives the exact Boolean boundary calculus.  It
defines the profile join with the identified coordinate and the selected three
of four freed vertices, then proves the constant-extension contradiction and
the four skip-position simplifications in both orientations.

`merge_boundary_criterion.rs` computes that relation and compares it with
direct exhaustive colouring and edge-deletion criticality.  The clean run
covered every both-degree-3 candidate in the four reported pairs:

```
Fano+Fano          1764 tested, 0 mismatches
Fano+witness       1512 tested, 0 mismatches
witness+Fano       1512 tested, 0 mismatches
witness+witness    1296 tested, 0 mismatches
TOTAL              6084 tested, 0 mismatches, exact=true
```

The same source was replayed from a clean `git archive` tree with
`rustfmt --check` and `rustc --edition=2021 -D warnings`; the normal run exited
0.  A deliberately false `--negative-canary` assertion exited 101, proving the
check fails loudly rather than treating a missing mismatch as success.

Rooted Lean build after importing the theorem modules: **18,383 jobs, exit 0**.

## Exact answer to the merge question

The coarse observation `Ext(H,e)={000,111}` explains UNSAT but cannot decide
criticality.  The exact criterion is:

* for every `f` in `X\{eX}`, join `Ext(X−eX−f,eX)` with `Ext(Y−eY,eY)` at the
  identified coordinate and require the chosen new edge to be NAE;
* for every `g` in `Y\{eY}`, use the symmetric join;
* deleting the new edge is automatically satisfiable because both critical
  remainders are colourable.

The merge is critical exactly when all these finite joins are nonempty.  This
is the missing second-deletion information; the one-sided test in `v123/ext.rs`
is necessary but not sufficient.

## Degree and chain arithmetic

The merged identified vertex has degree
`(dX(u)-1)+(dY(x)-1)`.  In the `{3,4}` range, degree ≤4 is equivalent to both
identified vertices having degree 3.  If a valid merge uses a 3-regular Fano
donor and a degree-3 host vertex, the arithmetic is exact: each step adds six
vertices and six edges, converts exactly one host degree-3 vertex to degree 4,
and leaves the donor's other vertices degree 3.  Thus conditional chain counts
are `n=m=7+6k`, `#deg4=k`, `#deg3=7+5k`, and `4n−3m=7+6k`.
`CodexMergeChainArithmetic.lean` proves these formulas while deliberately not
claiming that criticality survives every step.

## Answers to the current Fable questions

**P-Q1 (join precision):** resolved.  The full second-deletion join above is
the sufficient-and-necessary criterion.  The executable matches all 6,084
cases exactly; the one-sided `Ext` criterion was lossy.

**P-Q2 (Fano donor and irregular host):** the host irregularity does accumulate
exactly one degree-4 vertex per valid step; it does not violate the degree cap
or density arithmetic.  What is not proved is the rooted boundary invariant
that preserves criticality.  The verified 7→13→19 chain remains finite data.

**P-Q3 (1/18 and 2/18):** the denominator is explained at the candidate-count
level.  The n=9 witness has six degree-3 vertices, each of degree 3, hence 18
degree-3 edge incidences.  Per skip, Fano+witness has `21×18=378` candidates
and witness+witness has `18×18=324`; the observed failure numerators are
21/42 and 18/36.  The exact join now identifies the profile predicate whose
multiplicities must be counted.  A universal closed-form numerator is still
open.

## Answers to the six handoff questions

1. **Preservation:** UNSAT is proved; degree has an exact iff condition; the
   full criticality predicate is now characterized exactly.  The universal
   3-regular-side safe-subrule theorem remains open.
2. **Hajós literature:** no external theorem has been imported as if it
   matched this exact 3-uniform Property-B merge.  Names such as Hajós,
   Benzaken–Gravier–Škrekovski, and Kostochka–Stiebitz–Wirth require a theorem
   and hypothesis audit before being used here.
3. **λ≤2 characterization:** the paper's abstract is verified from arXiv
   (Yue, 2611.07856): it is a recursive characterization with an admissible
   Toft-split condition.  Our exact cut audit gives `lambda(Fano)=3` and
   `lambda(witness)=4`, so the two key base obstructions are outside its
   `λ≤2` class.  Recognition/coverage of any other strict-DEG4 subfamily is
   still open; it is not a closure route for the present merge chain.
4. **Conserved counts:** the affine-image obstruction is reusable: an affine
   subspace over GF(2) has cardinality a power of two; OR's seven satisfying
   assignments and NAE's six therefore cannot be universally affine under an
   invertible affine change.  This is local relation structure, not a global
   formula solver.
5. **n=33 primal:** still open.  The degree-6 dual certificate is a lower
   bound and cannot be relabelled as a degree-7 primal upper certificate.
6. **Proof-system lower bound:** no automatic consequence follows from an
   infinite critical family.  A named proof system, a simulation/interpolation
   theorem, and a quantitative measure are required; bounded-width or
   low-degree families can be infinite and easy.

## Exact remaining target

The central remaining question is now narrow and explicit: prove a rooted
boundary invariant closed under a safe Fano-donor merge, or exhibit a finite
counterexample.  A positive result would give an infinite connected critical
Property-B family and close the structural construction route.  It would not,
without a separate lower-bound theorem, settle P versus NP or prove that every
algorithm is superpolynomial.

## Further closure after the report

`rooted_safe_donor_join_criterion` has now been added to
`CodexMergeCriterion.lean`. It packages the exact sufficient condition for a
donor-side omission: if every host-side second deletion has a nonconstant
boundary profile, and every donor-side second deletion has the selected donor
terminal opposite the identified colour, then all second-deletion joins are
nonempty for skip 2 or skip 3. This is the reusable rooted invariant in its
minimal relation form. What remains is concrete discharge of those profile
conditions for an inductively generated host; the theorem itself is compiled
and audit-imported.
