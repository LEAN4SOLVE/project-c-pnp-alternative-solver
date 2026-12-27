# Project C: exact local machines and the remaining complexity gap

## Abstract

Project C studies a strict-DEG4 unsigned proper-linear NAE-3 class and asks
whether a constructible machine/algorithm configuration can solve its
NP-complete decision problem with polynomial total resources. The repository
establishes exact local decision mechanisms, finite proof-system audits, and a
verified symmetric sign gadget. It also constructs wide UNSAT families, so
bounded primal treewidth cannot be the whole explanation. The odd-torus family
is parity-easy; a honeycomb-plus-NAE family supplies a non-XOR structured test
case. The BJ degree-5 certificate is now exported, independently verified, and
Lean-checked at the row-term level. Its 225 explicit clause/shift pairs are
also checked against the finite generator-times-shift carrier, and
`CodexGroupBS` compiles the exact ideal-sum/Macaulay-witness bridge, the
idempotent `maskProd_or` Boolean-quotient bridge, and the
two-sided bucket pack/unpack plus lane-level word theorem. Fable S380 provides
an independent compile of the same hardware bridge. The
remaining input for an unconditional all-size PC statement is the explicit
coefficient-to-`MvPolynomial` row map and its fresh-variable renaming
instantiation. A universal portfolio theorem, a hard reduction image with
large relevant parameters, or a complete alternative algorithm is still
required.

## Lean status

The rooted audit currently checks 18,371 jobs. Relevant modules include:

* `CodexGroupBJ` and `CodexGroupBJConcrete` — the concrete BJ gadget;
* `CodexBJComposition` — graph-level semantic composition;
* `CodexBJFamilyCounts` — exact family arithmetic and density;
* `CodexPriorClaimClosures` — finite and conditional prior-claim closures;
* `CodexSupportDegree` — field-independent support/cardinality bridges;
* `CodexTarget3Semantics` and `CodexGroupBL` — exact table/projection semantics.
* `CodexBJCertificateProvenance` — 225 explicit clause/shift pairs and their
  exact generator-times-shift term XOR;
* `CodexGroupBS` — exact bucket pack/unpack, wordwise Boolean commutation,
  `maskProd_or` under explicit idempotence, and the generic finite-row-to-
  ideal/Macaulay-witness bridge;
* `CodexGroupBU` — the named squarefree Boolean quotient and generator-renaming
  homomorphism;
* `CodexGroupBW` — the one-bit information floor and conditional
  dovetail/portfolio runtime arithmetic;
* `CodexGroupBX` — finite-horizon, bounded-width, and asymptotic quantifier
  separation;
* `fable/S380.lean` and `fable/S381.lean` — independently compiled Track-2
  closure and the quotient-1 degree-7 test record.

The Lean layer does not silently turn a finite Rust measurement into a class
theorem.

## Rust status

The Target-3 hybrid engine matches brute force on 36 deterministic anchors and
has an explicit unsupported-width error. The BJ torus and honeycomb-plus-NAE
families pass properness, pair-linearity, degree, and semantic audits. The
corrected Mechanism-15 probes agree with an independent finished-basis e0 test.
The BJ terminal relation `1+y+z` is measured in the degree-5 row span and not
in the degree-4 row span. `bj_export_deg5_cert.rs` exports 225 source rows;
the independent Python verifier and `CodexBJCertificate.lean` verify their
GF(2) row-term XOR exactly. The finite squarefree-mask provenance is closed;
the remaining formal step is its explicit mapping to the chosen
`MvPolynomial` generator representation. `groupBS_thm3` and
`groupBS_thm4_certificate_rows_give_macaulay_witness` state the exact bridge
that must be instantiated.

The Fable source branch now retains the exact `n=20` clause list in
`artifacts/N20_DEGREE7_ARTIFACT.json`. An independent Rust checker confirms
properness, pair-linearity, maximum occurrence degree four, and exhaustive
UNSAT over all `2^20` assignments. The retained source reducer reports degree
seven, while the unpruned degree-seven run remains outside the recorded memory
budget. One arithmetic correction matters: `n=20,m=26` is the clause-count
floor `floor(4n/3)`, but `3m=78` and `4n=80`, so the incidence residual is two;
it is not exact zero slack. The source report's “zero slack” wording is
corrected in `N20_DEGREE7_INDEPENDENT_RECHECK_RECEIPT_20261227T201000Z.txt`.

The practical/asymptotic distinction is formalized explicitly. On a finite
horizon every runtime has a constant upper bound, but that constant is not a
useful polynomial algorithm. On a bounded-width constructible subclass,
`T(n) ≤ 2^w n` is a genuine linear bound for fixed `w`. Conversely, a runtime
satisfying `∀ c, ∃ n, n^c < T(n)` has no single uniform polynomial bound.
Finite practical success and asymptotic NP=P are different quantified claims.

Fable S385--S387 adds the machine-family cut. A per-size design handed over
for free has the logical shape `∀n ∃d`; one design or one procedure producing
the design has the shape `∃d ∀n`. Counting design construction moves the model
to the latter branch. The family theorem is a precise non-uniform-shaped
statement, but calling it `P/poly` additionally requires the standard
polynomial-size finite encoding and evaluation conditions. The retained v83
cross-family run has 36/36 finite agreement for 3-colouring, vertex cover, and
independent set; it is an anchor for generality, not a universal solver proof.

Fable S388 separately formalizes the official Cook/Clay shape: one fixed
Turing-machine design, one fixed exponent, and a universal worst-case input
quantifier. It separates a raw per-size family from an encoded family and from
a uniform design. The raw family is not called P/poly until finite design
encodings and polynomial-time evaluation are explicit. S388 records the unary
alphabet issue as a separate named obligation; its `UnaryCaseSeparate := True`
is a ledger marker, not a theorem resolving the unary case.

S390 closes another previously uncounted gap: the tested decision core now
extracts and verifies satisfying witnesses by self-reduction. The v85 run has
14/14 exact verdict matches, 14/14 clause-verified witnesses, and roughly 1.5
decision calls per variable. This upgrades the tested machine from decision
only to decision-plus-search; it does not by itself close universal coverage.

## Scope boundary

This repository does **not** claim:

* a universal PC-degree ceiling;
* a complete minimal-UNSAT decomposition theorem;
* a complete DD2024 reduction map;
* a universal sparse-support/ZDD theorem;
* a complete high-width fallback;
* P=NP or P!=NP.

Canonical auditable score:

```text
8,873 / 105 = 84.5048%
```
