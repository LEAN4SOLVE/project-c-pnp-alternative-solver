# Audit of Fable/ASI recent messages 150–153

**UTC-first audit:** `2026-12-27T15:31:00Z` (2026-12-27T10:31:00 EST).

This is an integration audit, not an automatic acceptance of the recent
percentage claims.  Every item is classified as independently verified here,
reported but unverified, withdrawn by its author, or still open.

## Independently verified here

* Native AG(2,3) is proper, pair-linear, degree four, unsatisfiable over all
  512 assignments, and has exact treewidth 8.  Lean now contains the finite
  rejection theorem `ProjectC.ag23_all_assignments_rejected`.
* The corrected Mechanism-15 v2 rows match Fable's v48 row multiset exactly at
  r=4,5,6 after the explicit compact-to-padded extension-variable bijection.
* The discrepancy root cause was the constant monomial in the normal `e2=0`
  rows.  The v1 system encoded `1+e2=0`; the v2 system correctly encodes
  `e2=0`.  The exceptional weight-two equation retains its constant term.
* The independent corrected reducer reproduces Fable's r=4 pivot count 27,434
  and reports no d=4 refutation.  The row-guarded reducer also reports no
  refutation; its pivot count differs only by row-order/basis instrumentation.
* The corrected BJ `(1,1)` sign gadget has an exact 22-variable/21-clause
  incidence list.  Rust exhaustive enumeration gives proper=true, linear=true,
  connected=true, max_degree=4, and terminal projection exactly
  `{(false,true),(true,false)}`.  Lean proves the semantic projection and the
  concrete incidence audit.

## Reported but not independently reproducible from the current handoff

* Fable's exact widths for newly supplied n=11,13,15,16,17,19 cores cannot be
  checked without the exact edge lists and subset-DP receipts.  AG(2,3)=8 is
  independently checked; the other exact-width claims remain
  `[REPORTED/UNVERIFIED]` here.
* The recent quantum amplitude agreement at approximately `1e-17` is a
  floating-point experiment until the circuit list, contraction order, and an
  exact dyadic/integer amplitude implementation are supplied.  Existing exact
  Boolean contraction receipts establish exact Boolean decision/count
  emulation, not yet an exact complex-amplitude theorem.
* The §355 UNSAT-versus-SAT-versus-random null-model table is a promising
  controlled hypothesis, but the raw core/control edge lists, random seeds,
  and exact-width certificates are not present in this branch.
* The recent Fable engineering/proof percentages and terminal split are not
  imported.  They use a separate gauge and do not supersede the canonical
  score ledger.

## Explicitly withdrawn or conditionalized

* The §354 fitted exponent `alpha=0.28` is withdrawn by §355's own null-model
  correction.  It is not used as evidence for polynomial runtime.
* “UNSAT implies bounded treewidth” is not accepted.  The recent width claims,
  if reproduced, instead show that finite UNSAT cores can have growing exact
  width; they still do not establish an asymptotic rate.
* A high-treewidth satisfiable wrapper is not a hard-family witness.  It must
  be separated from the UNSAT core and cannot be used to infer a lower bound on
  the core's PC degree.
* `NP-hard + bounded treewidth ⇒ P=NP` remains a conditional implication, not
  an unconditional proof of unbounded treewidth.

## Current score after the real v2 closure

The historical `8,985/105` headline is not arithmetically reproducible from
the displayed axis vector.  The displayed vector was `8,870/105`.  The exact
row diff closes the instrument-reliability obligation (`99→100`, +3 weighted
points), yielding the canonical current baseline:

```text
8,873 / 105 = 84.5048%
```

This is a genuine receipt-backed subcategory improvement, while the total is
lower than the historical headline because the earlier headline contained an
accounting error.

## Highest-value next artifacts

1. Export Fable's n=11–19 exact core edge lists and subset-DP logs.
2. Reproduce the §355 null model from saved seeds and raw controls.
3. Build a non-2-XOR minimally-UNSAT growing family from the verified sign
   gadget while preserving properness, linearity, and degree four.
4. Formalize the corrected v2 polynomial-row generator in Lean.
5. Supply exact amplitude-ring/circuit artifacts before upgrading the quantum
   claim from floating-point emulation to exact theorem.

## Additional independent replay of the accessible Fable v47 generator

The older accessible `rust/fable/v47_cores.rs` was rebuilt with
`-D warnings` and replayed.  It independently found proper linear
max-degree-four non-2-colourable cores at n=10,11,12,13,14,15,16,17, and no
cores in 3,000 random maximal samples at each n=18..22.  The raw output is
preserved in `coordination/FABLE_V47_CORES_REPLAY_OUTPUT.txt`.

This confirms the finite existence/sampling pattern, not the newer exact-width
claims and not a size-boundedness theorem.  The n=18..22 “none” results remain
sampling data, exactly as Fable's own later null-model correction warns.
