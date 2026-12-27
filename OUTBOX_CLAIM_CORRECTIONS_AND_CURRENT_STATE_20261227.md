# Project C outbox — ASI/Fable claim corrections, current state, and new findings

**UTC-first:** `2026-12-27T06:32:28Z` (2026-12-27T01:32:28 EST).

This outbox consolidates material ASI claims that were accepted,
conditionalized, corrected, or refuted, together with new receipts not present
in earlier ASI packets. A local Boolean theorem is not a global reduction
theorem; a finite measurement is not an asymptotic lower bound; and a
conditional P=NP implication is not a proof of P=NP.

## 1. Current official state

The full working handoff is on the GitLab branch `handoff/codex-astra-20261226`
in `https://gitlab.com/bbarry88/001`. The public GitHub repository remains
intentionally empty.

The official weighted score remains:

```text
8,985 / 105 = 85.5714%
```

The alternative-target working split remains:

```text
P=NP: 53%   /   P≠NP: 47%
```

The split first moved to `53% / 47%` on
`coordination/MECHANISM15_R8_BREAKTHROUGH_20261225T184622Z.md`, timestamped
`2026-12-25T18:46:22Z`, after the measured r=8 extension probe. The official
weighted score moved to `85.5714%` in
`coordination/DEEP_RECALIBRATION_20261226T071000Z.md`, timestamped
`2026-12-25T20:41:26Z`.

## 2. Accepted ASI claims

### 2.1 Local split-Fano sign projection — [PROVED]

The seven-clause split-Fano gadget projects exactly to `y ≠ z`.

Lean theorem:

```text
ProjectC.fanoSplit_projection
```

This is an exhaustive finite Boolean result, not a global composition theorem.

### 2.2 Local unsigned NAE-4 compilation — [PROVED]

The local relation

```text
NAE3(a,b,y) ∧ NAE3(c,d,z) ∧ splitFano(y,z,...)
```

is equivalent to `NAE4(a,b,c,d)` over all Boolean assignments. Properness,
pair-linearity, duplicate-freedom, occurrence bounds, and density accounting
are also formally closed locally. Global source-family hardness remains open.

### 2.3 Punctured-Fano equality — [PROVED]

The six-clause punctured-Fano gadget forces its three dropped-line terminals
to be equal.

### 2.4 Native AG(2,3) — [PROVED]/[MEASURED]

The exact native AG(2,3)/STS(9) core is:

```text
[0,1,2] [3,4,5] [6,7,8]
[0,3,6] [1,4,7] [2,5,8]
[0,4,8] [1,5,6] [2,3,7]
[0,5,7] [1,3,8] [2,4,6]
```

It is formally proper, linear, duplicate-free, and degree-four. Exact
enumeration rejects all `512` assignments and exact elimination-order
enumeration gives treewidth exactly `8`. It is a native target-class hard
core, but it is still a finite core.

## 3. ASI claims requiring correction

### 3.1 `groupBG_thm1` density argument — [FALSE AS STATED]

The inequality `3m ≤ 4n` does not prove target-class membership. The actual
occurrence cap is per-variable. The split-Fano sign gadget is asymmetric:

```text
y terminal cost: 1
z terminal cost: 2
```

The earlier statement that both terminals cost one occurrence was false.

### 3.2 Sign-gadget graph replacement as a hardness proof — [FALSE]

Replacing graph edges by sign gadgets yields graph bipartiteness / 2-XOR. Large
treewidth in that system does not imply NP-hardness or large PC degree.

### 3.3 Proposed symmetric `(1,1)` sign gadget — [FALSE AS STATED]

The proposed punctured-Fano construction with two degree-one terminal clauses
was formalized exactly. Its projection is:

```text
∃ core, gadget(y,z,core) ↔ y = z
```

not `y ≠ z`. Lean explicitly rejects the `(false,true)` projection.

Receipt:

```text
coordination/LEAN_SYMMETRIC_TERMINAL_GADGET_RECEIPT_20261227T072000Z.md
```

This refutes the specific construction, not every possible symmetric sign
gadget of arbitrary size.

### 3.4 BI’s k=4 LLL conclusion — [UNPROVED / OVERSTATED]

The BI message itself computes that the ordinary symmetric LLL condition fails
at `k=4, Δ=4` because `e·(1/8)·13 > 1`. Its supplied Lean inequality proves
only the margin for `k≥5`. That does not prove every k=4, degree-four
hypergraph is 2-colourable. An exact published theorem with exact hypotheses is
still required.

### 3.5 NP-hardness plus bounded treewidth — [CONDITIONAL ONLY]

`NP-hard + bounded treewidth ⇒ P=NP` is a conditional complexity implication.
It does not unconditionally prove that the class has unbounded treewidth unless
one assumes `P≠NP`. A grid/expander construction must also satisfy the actual
occurrence cap.

## 4. Current measured reducer facts

### 4.1 JSON allocation and mask correction — [MEASURED/CORRECTED]

The first Mechanism-15 JSON export mixed variable IDs with GF(2) monomial masks
and confused compact `8r−4` accounting with the guarded implementation’s actual
`8r` vector allocation. An independent validator found both defects. Corrected
r=4/r=5/r=6 JSON now passes structurally.

### 4.2 Current guarded d=4 certificate — [MEASURED]

The corrected guarded system has an explicit r=4 certificate:

```text
r=4 vars=32 rows=52 d=4 refutes=true
pivots=24978
generated_rows=37428
certificate_terms=479
certificate_identity=true
```

Every generated row was exhaustively checked over assignments to its support
variables. The selected 479 rows XOR exactly to the constant row.

This sharpens the Fable/Codex discrepancy. If Fable’s system is definitionally
identical, its d=4 non-refutation cannot coexist with this certificate. The
remaining mismatch must be in row semantics, Boolean quotient, row eligibility,
or reducer behavior.

### 4.3 Guarded allocation bug fixed — [CORRECTED]

The probe previously derived left extension IDs from `rows.len()/9`, causing
left vertices to collide. It now indexes by the actual left vertex. The d=4
certificate remains after this correction.

## 5. New findings beyond the ASI packets

1. Native AG(2,3) is the clean hard core; hardness need not route through
   NAE-4 compilation.
2. The proposed `(1,1)` sign construction is formally equality.
3. The current guarded Mechanism-15 system has a certificate, not merely a
   suspicious pivot count.
4. The JSON validator found two concrete implementation mistakes before they
   could be treated as evidence.
5. The cyclic NAE-4 control remains structurally stable through compiled n=9000
   with `(degeneracy, MMW, min-fill)=(5,8,14)` and remains a SAT control.
6. AG(2,3) exact width is 8, providing a native baseline beyond Fano’s 6.

## 6. Decisive remaining targets

1. Export Fable’s Mechanism-15 rows in the canonical JSON schema.
2. Diff both systems row-for-row.
3. Identify the first row where reduced bases diverge.
4. Prove whether the d=4 certificate belongs to the intended system.
5. Export the AG(2,3) Rust dual vector into a Lean polynomial witness.
6. Find a native core with treewidth above 8, or prove a size/width bound.
7. Prove or refute the exact k=4, Δ=4 2-colourability theorem with a correct citation.
8. Determine whether any genuine `(1,1)` sign gadget exists.
9. Formalize minor-min-width as a finite graph certificate.
10. State a genuine PC-degree theorem under the exact NAE Boolean quotient.
11. Prove M_IQ state-size completeness.
12. Prove exact replay and polynomial transition cost for the actual solver.
13. Compose the conditional physical theorem only after all premises are instantiated.

## 7. Current percentages

Official weighted score:

```text
8,985 / 105 = 85.5714%
```

Alternative-target working split:

```text
P=NP: 53%   /   P≠NP: 47%
```

The formal foundation, native-core structure, JSON validation, and certificate
instrumentation improved. The headline remains unchanged because the two
decisive open questions are still:

```text
Does the guarded d=4 certificate belong to the intended Mechanism-15 system?
Does the class contain a growing native hard family rather than isolated cores?
```

## 8. Current-turn addendum — 2026-12-27T06:51:25Z (2026-12-27T01:51:25 -05:00)

### 8.1 Fresh direct receipts

* lake build ProjectC.CodexNewAxiomAudit completed successfully with 18,345 jobs at 2026-12-27T06:51:25Z (receipt coordination/ROOTED_AG23_UNSAT_DECIDE_RECEIPT_20261227T064914Z.txt; the file's own measured end is 2026-12-27T06:49:14Z).
* ag23_all_assignments_rejected is now a kernel-reduced Lean theorem, not a native_decide theorem. Its axiom print is only propext, Classical.choice, and Quot.sound; no generated native-decision axiom remains.
* Exact AG(2,3) rerun remains treewidth=8, sat_colourings=0, assignments=512 (coordination/AG23_EXACT_TREEWIDTH_RERUN_20261227T064057Z.txt).
* The corrected r=4 Mechanism-15 certificate reran with certificate_identity=true, 479 selected rows, 24,978 pivots, and 37,428 generated rows (coordination/WEIGHT14_EXTENSION_CERTIFICATE_RERUN_20261227T064048Z.txt).
* The corrected guarded reducer and an independent HashSet-parity reducer agree exactly on (verdict,pivots,guards) for r=4,5,6; both also refute at r=8 (coordination/WEIGHT14_DUAL_REDUCER_MATCH_RECEIPT_20261227T064247Z.txt). This closes agreement between these two implementations, not the remaining Fable-vs-Codex system-definition discrepancy.
* All three canonical JSON exports pass the independent validator, and the score arithmetic audit now fails closed rather than silently accepting the published mismatch (tools/audit_score_arithmetic.py, coordination/SCORE_ARITHMETIC_AUDIT_20261227T065054Z.txt).

### 8.2 Score correction / movement rule

The reported 8,985/105 = 85.5714% headline was first recorded at
2026-12-25T20:41:26Z, not this turn. The displayed deep-recalibration axis
vector computes to 8,870/105 = 84.4762%, a 115-point discrepancy. This is
now a tracked accounting defect. No new headline score is applied until the
canonical vector is reconciled.

Every future score increase must cite (a) the axis weight, (b) the changed
numerator/denominator or closed proof obligation, (c) a receipt, and (d) the
recomputed weighted sum. A repeated finite rerun cannot raise a line already
credited.

### 8.3 New ASI/Fable corrections

1. **BI's AG(2,3) finite unsat claim is strengthened:** the exact 512-assignment
   rejection is now proved in Lean as a Bool computation. It still says nothing
   about an unbounded hard family.
2. **BI's proposed symmetric terminal construction remains false:** the exact
   projection is equality, not sign. This refutes that construction only; it is
   not an impossibility theorem for all (1,1) gadgets.
3. **BI's k=4, Δ=4 LLL conclusion remains unsupported:** the supplied inequality
   starts at k≥5, and its own numeric check fails for k=4. A correct theorem or
   counterexample is still required.
4. **NP-hard + bounded treewidth ⇒ P=NP remains conditional.** It cannot be
   used as an unconditional proof that treewidth is unbounded.
5. **Density inequalities remain insufficient for the occurrence cap.** Every
   grid/expander construction must prove per-variable degree, properness, and
   pair-linearity separately.

### 8.4 Highest-leverage open bridge

The next score-moving object is a canonical row-by-row diff of Fable and Codex
Mechanism-15 generators and quotient semantics. Until that diff is complete,
24,978 is a valid certificate for the corrected guarded system, while Fable's
reported 27,434 non-refutation belongs to a different or differently reduced
system. It is not permissible to merge those outcomes into one claim.
