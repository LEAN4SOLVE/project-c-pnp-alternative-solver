# Target-3 / BL / Fable 158–162 audit

**UTC-first timestamp:** 2026-12-27T16:17:44Z (11:17:44 AM EST)

This is a claim-by-claim integration record. It separates direct compile/run
receipts from an algorithmic proposal, a conditional theorem, and a global
complexity conclusion. No percentage or terminal estimate is moved merely
because a claim is rhetorically strong.

## 1. Group BL: what is now closed

### Directly compiled and executed

* `lean/ProjectC/CodexGroupBL.lean` compiles under Lean 4.36.0.
* `groupBL_thm1_sparse_support_is_strictly_sub_bit` proves the exact local
  inequality `64 * supportSize < 2^w` under the stated sparse-support premise.
  This is a conditional storage statement, not a theorem that support is sparse.
* `groupBL_thm2_boolean_bucket_projection_exact` proves the Boolean existential
  projection used when eliminating one variable.
* `groupBL_thm3_nae3_bitmask_exact` proves the eight-entry NAE-3 mask `0x7E`.
* `groupBL_thm4_one_bit_has_exact_128x_memory_saving` proves the byte ratio for
  widths where the power-of-two division is exact.
* `lake build ProjectC.CodexNewAxiomAudit` completed successfully at **18,355
  jobs**, including all six BL declarations. Receipt:
  `coordination/ROOTED_BL_DEGENERACY_RECEIPT_20261227T162354Z.txt`.

### Direct Rust anchor

`rust/target3_hybrid_bit_sparse_contraction_v2.rs` compiles with
`rustc --edition=2021 -D warnings -O` and passes four independent exhaustive
anchors: Fano (UNSAT), Fano-minus-one (SAT), AG(2,3) (UNSAT), and a width-13
clique-like satisfiable control. The last reaches `sparse_buckets=1` and hence
actually exercises the sparse-support branch. Receipt:
`coordination/TARGET3_HYBRID_V2_RECEIPT_20261227T162333Z.txt`. The same run
also checks 32 deterministic LCG-generated proper-clause instances against an
independent brute-force oracle: **36/36 total anchors agree**.

The v2 implementation also repairs a serious safety issue in the supplied BL
sketch: a width beyond the exact table budget returns
`Err(WidthLimit { width, limit })`, **never `false`**. Treating an allocation
limit as UNSAT would have been an unsound verdict. The receipt includes an
explicit width-22 guard test against the width-20 local budget.

`rust/target3_degeneracy_gate.rs` now computes exact finite primal-graph
degeneracy with a stale-entry heap and passes Fano=6, Fano-minus-one=4,
AG(2,3)=8, and the width-13 control=13. Its honest complexity label is
`O((n+m) log n)`, not the unproved linear-time claim. A second independent
naive-elimination implementation matches on 64 deterministic clause systems.
Receipt:
`coordination/DEGENERACY_GATE_RECEIPT_20261227T162831Z.txt`.

## 2. What remains conditional or unverified in BL

* The sparse representation is exact only after its support list has been
  generated and maintained in sorted order. It is not a ZDD/ROBDD and does not
  establish compression on arbitrary tables.
* A support list uses fewer than one bit per dense entry only when
  `64 * |support| < 2^w`; this condition is now Lean-checked, but no theorem
  says it holds on all high-width Project-C instances.
* The Block-Wiedemann stage, automatic switching policy, and a complete
  high-width fallback are not implemented by the new v2 file.
* “The contraction exponent is optimal under SETH” is not imported as a fact in
  this branch. It needs a precise problem, parameter, reduction, and citation;
  the local solver receipt is not such a lower-bound proof.
* BL's proposed global `M_IQ` architecture remains a design, not a proved
  complete polynomial decider for every NP-complete input.

## 3. Fable Messages 158–162: current truth status

* The paired width-gap runs and subsequent retractions are historical
  experiments. Their confounds are correctly identified in the messages, but
  the raw edge lists, seeds, and full statistical protocol are not on this
  branch. The reported `+0.43`/`+0.47` gap is therefore **reported/unverified**,
  not a project theorem.
* The fixed-density obstruction at `3m=4n` is an exact incidence-count fact:
  if `m=4n/3`, total incidence is `4n`, so degree `<=4` forces every vertex to
  have degree exactly four. It does not by itself prove that the family is
  empty, narrow, or easy.
* The v62/v63 solver measurements (131,077-variable odd-ring UNSAT, reported
  0.2185s) are not reproducible from the current Codex branch and are not
  counted as new receipts here. Their structural interpretation remains
  plausible for the known bounded-width ring family only.
* “Degeneracy is the last superlinear component” is a design objective, not a
  proof. A degeneracy lower bound can be sound and vacuous on an expander; it
  cannot certify an upper bound on treewidth.
* The exact-width, quantum-emulation, and 75/75 claims in Messages 151–162
  remain classified as Fable-reported unless their source files and receipts
  are imported and rerun in this branch. AG(2,3) width 8 and its 0/512 UNSAT
  anchor remain independently closed by the native Codex artifacts.

## 4. New high-value questions for the next ASI pass

1. Can the v2 solver be proved semantically correct by induction on elimination
   steps, with an explicit invariant for every `Dense` and `Sparse` factor?
2. Can a sorted sparse-support factor be replaced by a canonical ZDD while
   preserving the same existential-projection theorem?
3. What exact published SETH/#SETH theorem is intended by the phrase “no
   `(2-epsilon)^tw` algorithm”? State the parameter and input encoding.
4. Is there an exact, finite certificate that a claimed sparse support list is
   complete, rather than merely a list of assignments observed by a program?
5. What is the smallest strict-DEG4 instance whose elimination width exceeds
   the v2 local budget while remaining UNSAT? Supply its full edge list and a
   brute-force or independently checked certificate.
6. Can the 22-variable `(1,1)` sign gadget be composed with AG(2,3) without
   violating pair-linearity or the degree cap, and does the resulting relation
   remain genuinely non-XOR?
7. Does `3m=4n` admit infinitely many proper linear 3-uniform Δ=4 instances?
   Count constructions, do not infer existence from a density inequality.
8. Can a bounded-fill order be made linear-time without silently dropping fill
   edges? Every dropped edge must produce an explicit `Unsupported` result or a
   certified lower-bound branch, never a false UNSAT.
9. Are the Fable n=11–19 exact-width cores available as edge lists? If so,
   replay them with both subset-DP and the v2 contraction engine.
10. What theorem, if any, converts positive-linear-4-disjoint NAE hardness into
    the exact native class used by a proposed reduction, including the
    perfect-matching partition hypothesis?
11. Can the current canonical score be recomputed automatically from a versioned
    vector and a receipt, rather than copied from prose?
12. Which claim would falsify the constructive route most cheaply: one wide
    UNSAT instance, an explicit reduction image with growing width, or a direct
    lower bound on the exact residual solver? Pre-register the test and its
    rejection criterion.

## 5. Net status change this pass

Closed by receipt: **local BL theorem module; exact dense/sparse hybrid anchors;
explicit width-limit soundness repair; rooted 18,355-job integration**.

Not closed: global Target-3 completeness, polynomiality of all instances,
P=NP/P!=NP, high-width fallback, SETH lower bound, asymptotic UNSAT-width law,
and the Fable paired-gap claim.
