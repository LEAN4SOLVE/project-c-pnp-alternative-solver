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
`CodexGroupBS` compiles the exact ideal-sum/Macaulay-witness bridge. The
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
* `CodexGroupBS` — exact bucket pack/unpack, wordwise Boolean commutation, and
  the generic finite-row-to-ideal/Macaulay-witness bridge.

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
