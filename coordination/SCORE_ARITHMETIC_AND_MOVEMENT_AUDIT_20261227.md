# Score arithmetic audit and receipt-gated movement plan

**UTC-first audit time:** `2026-12-27T06:39:00Z` (2026-12-27T01:39:00 EST; EST is derived from the instant, not guessed).

This file answers two separate questions:

1. **When did the reported percentages move?**
2. **What evidence would necessarily move each score line rather than merely make the report sound stronger?**

It also checks the arithmetic of the latest published score. A score is not a
theorem and is not allowed to become a moving target; it must be reproducible
from a named weight vector and a receipt for every changed coordinate.

## 1. Timestamped score history actually present in the repository

| quantity | value | first recorded in | timestamp in that record | status |
|---|---:|---|---|---|
| first 53/47 terminal split | P=NP 53%, P≠NP 47% | `coordination/MECHANISM15_R8_BREAKTHROUGH_20261225T184622Z.md` | `2026-12-25T18:46:22Z` | historical calibrated estimate |
| latest official weighted headline | `8,985 / 105 = 85.5714%` | `coordination/DEEP_RECALIBRATION_20261226T071000Z.md` | `2026-12-25T20:41:26Z` inside the file | reported, but its axis vector is not reproduced there |
| current wall clock at this audit | — | measured with `DateTimeOffset.UtcNow` | `2026-12-27T06:36:36Z` | direct measurement |

The report therefore did **not** move to 85.5714% at the time of the current
turn; that number was already recorded at `2026-12-25T20:41:26Z`. The 53/47
terminal split was recorded earlier, at `2026-12-25T18:46:22Z`.

## 2. Arithmetic defect in the latest score presentation

The fifteen-axis table in `DEEP_RECALIBRATION_20261226T071000Z.md` lists these
weights and percentages:

```text
weights = [7,9,10,6,6,15,15,11,3,3,5,4,3,2,6]
scores  = [100,98,100,100,95,81,74,92,99,34,55,37,63,88,99]
```

The weights sum to `105`, but the weighted sum is:

```text
7*100 + 9*98 + 10*100 + 6*100 + 6*95 + 15*81 + 15*74
+ 11*92 + 3*99 + 3*34 + 5*55 + 4*37 + 3*63 + 2*88 + 6*99
= 8,870,
```

so that displayed vector evaluates to `8,870 / 105 = 84.4762%`, **not**
`8,985 / 105 = 85.5714%`. The discrepancy is `115` weighted points, or
`1.0952` percentage points. This is an accounting inconsistency, not a
mathematical result. The official headline is therefore preserved as a
historical reported value, but no new score movement should be claimed until a
single canonical vector is published and recomputed.

The full vector being reprinted, without silently repairing it, is:

| # | axis | weight | displayed current |
|---:|---|---:|---:|
| 1 | Formal foundation | 7 | 100 |
| 2 | Reduction | 9 | 98 |
| 3 | Target-class structure | 10 | 100 |
| 4 | Proof-system power | 6 | 100 |
| 5 | Certificate discovery | 6 | 95 |
| 6 | Mechanism closure | 15 | 81 |
| 7 | Inventory exhaustiveness | 15 | 74 |
| 8 | Runtime assembly | 11 | 92 |
| 9 | Instrument reliability | 3 | 99 |
| 10 | Prediction calibration | 3 | 34 |
| 11 | Hard-instance accessibility | 5 | 55 |
| 12 | Structured-hardness coverage | 4 | 37 |
| 13 | Exponent gap | 3 | 63 |
| 14 | Information-state efficiency | 2 | 88 |
| 15 | Non-vacuity density | 6 | 99 |

The vector is an evidence snapshot, not a theorem. Its arithmetic is now
machine-checked and intentionally fails until the owner chooses one canonical
score ledger.

For comparison, the older sustained snapshot (`METRIC_UPDATE_SUSTAINED_...`)
also lists a vector which evaluates to `8,808 / 105 = 83.8857%`, while its
headline says `8,900 / 105 = 84.7619%`. The same kind of mismatch occurred
before; it is now explicitly tracked rather than silently carried forward.

## 3. Exact movement law

For the fifteen-axis model, with weight `w_i` and percentage `s_i`,

```text
score = (Σ w_i*s_i) / 105.
```

One honest percentage-point increase on one axis moves the headline by exactly
`w_i/105` percentage points:

| axis | weight | one axis point moves total by |
|---|---:|---:|
| Formal foundation | 7 | 0.0667 pp |
| Reduction | 9 | 0.0857 pp |
| Target-class structure | 10 | 0.0952 pp |
| Proof-system power | 6 | 0.0571 pp |
| Certificate discovery | 6 | 0.0571 pp |
| Mechanism closure | 15 | 0.1429 pp |
| Inventory exhaustiveness | 15 | 0.1429 pp |
| Runtime assembly | 11 | 0.1048 pp |
| Instrument reliability | 3 | 0.0286 pp |
| Prediction calibration | 3 | 0.0286 pp |
| Hard-instance accessibility | 5 | 0.0476 pp |
| Structured-hardness coverage | 4 | 0.0381 pp |
| Exponent gap | 3 | 0.0286 pp |
| Information-state efficiency | 2 | 0.0190 pp |
| Non-vacuity density | 6 | 0.0571 pp |

This is the necessary condition for a score increase. A rerun that merely
repeats an already credited receipt moves no axis. A new artifact must change
the numerator/denominator or close a named proof obligation.

## 4. Receipt that can move each axis

| axis | the only kind of evidence that can move it honestly | current relevant state |
|---|---|---|
| Formal foundation | rooted build plus `#print axioms`, no `sorryAx`/custom axiom | already at the stated ceiling in the deep snapshot; fresh rooted build passed 18,345 jobs |
| Reduction | full source-to-target construction, global satisfiability equivalence, and bounded-occurrence proof | open; local NAE4/Fano-split equivalence is not global NP-hardness |
| Target-class structure | native or compiled proof of properness, pair-linearity, connectedness, and exact occurrence cap for the family | native AG(2,3) closed; family theorem open |
| Proof-system power | sound and complete degree/ideal theorem under the actual squarefree Boolean quotient | local transfer carriers exist; global completeness open |
| Certificate discovery | certificate on a genuinely new, necessary-hard family, independently checked | guarded r=4 certificate now exists; intended-system identity remains open |
| Mechanism closure | semantic soundness **and** completeness/cost for the mechanism on all inputs in scope | local gadget semantics closed; global solver completeness open |
| Inventory exhaustiveness | exhaustive mechanism taxonomy or proof that every remaining route is covered | not closed; ASI route lists are proposals, not proofs |
| Runtime assembly | executable reducer with Lean transition refinement, termination, and measured counters | finite regression receipts exist; universal loop theorem open |
| Instrument reliability | independent implementation, exhaustive small oracle, row guards, and deliberate corruption rejection | substantially improved; current discrepancy still requires canonical row diff |
| Prediction calibration | pre-registered prediction plus outcome, with denominator and misses retained | legacy 99.984999% footer withdrawn; use the explicit project ledger only |
| Hard-instance accessibility | nontrivial family whose degree/width grows or a theorem that it cannot | native AG(2,3) is finite; growing family open |
| Structured-hardness coverage | distinct structured families with ground-truth status and exact resource measurements | many finite controls, no asymptotic lower-bound family |
| Exponent gap | a proved implementation bound, not only a fitted or conditional exponent | conditional arithmetic exists; actual complete algorithm bound open |
| Information-state efficiency | exact state representation, replay/refinement, and polynomial size bound | local state/bit packing receipts exist; completeness open |
| Non-vacuity density | every strong statement paired with a checked witness or explicitly marked open | improved; latest outbox and receipts are the mechanism |

## 5. New receipt-backed facts at this audit

These are real progress, but their score effects are intentionally not invented
until the canonical score vector is repaired:

* `lake build ProjectC.CodexNewAxiomAudit` completed successfully with
  `18,345` jobs at `2026-12-27T06:37:28Z` (receipt:
  `ROOTED_NEW_AXIOM_AUDIT_RECEIPT_20261227T063728Z.txt`).
* The rooted audit was rerun after adding the finite AG(2,3) rejection theorem
  and completed successfully with `18,345` jobs at `2026-12-27T06:49:14Z`
  (receipt:
  `ROOTED_AG23_UNSAT_DECIDE_RECEIPT_20261227T064914Z.txt`).
* The canonical `ProjectC` target completed with `18,252` jobs at
  `2026-12-27T06:37:07Z` (receipt:
  `ROOT_BUILD_RECEIPT_20261227T063707Z.txt`).
* `integrity_audit.py` completed with exit code 0 at
  `2026-12-27T06:37:59Z`; it found zero real `sorry` terms in the canonical
  file (receipt `INTEGRITY_AUDIT_RECEIPT_20261227T063759Z.txt`).
* The corrected Mechanism-15 r=4 certificate reran with
  `certificate_identity=true`, 479 terms, 24,978 pivots, and exit code 0 at
  `2026-12-27T06:40:49Z` (receipt
  `WEIGHT14_EXTENSION_CERTIFICATE_RERUN_20261227T064048Z.txt`).
* The three canonical JSON exports passed the independent validator, and the
  AG(2,3) exact instrument again returned treewidth 8 and `0/512` satisfying
  assignments (receipts
  `WEIGHT14_JSON_VALIDATION_RERUN_20261227T064057Z.txt` and
  `AG23_EXACT_TREEWIDTH_RERUN_20261227T064057Z.txt`).

The certificate is a stronger local result than a pivot count, but it still
does not identify the Fable/Codex system discrepancy or establish a universal
degree bound.

## 6. The three score-moving targets with the highest leverage

1. **Canonical row diff:** export Fable's and Codex's exact rows into the same
   JSON schema; compare row hashes and first divergence. This can move
   instrument reliability, certificate discovery, and proof-system power, but
   only after the intended generator semantics are fixed.
2. **Native hard-family theorem or counterexample:** either produce a growing
   proper-linear degree-four family with a necessary resource lower bound, or
   prove a universal bound. This is the only artifact that can move the three
   terminal axes (accessibility, structured hardness, exponent gap) materially.
3. **Refined solver theorem:** formalize the actual Rust row generator,
   certificate checker, termination potential, and state-size/resource bound in
   Lean. This can move runtime assembly, mechanism closure, information-state
   efficiency, and the physical conditional bridge without changing the
   terminal P/NP estimate by itself.

## 7. What is **not** allowed to move a line

* another rerun of the same finite easy family;
* a score with no numerator/denominator;
* treating `NP-hard + bounded treewidth ⇒ P=NP` as an unconditional theorem;
* treating density as an occurrence-cap proof;
* treating a semantic gadget equivalence as a degree-reduction theorem;
* treating a certificate for one generated system as a certificate for a
  differently generated system;
* replacing a missing universal proof with a larger engineering number.

## 8. v2 canonical reconciliation — 2026-12-27T15:30:03Z (2026-12-27T10:30:03 -05:00)

The row-level diff closed the prior reducer discrepancy.  The v1 normal
e2_zero family incorrectly included constant mask 0, encoding 1+e2=0
where the intended weight-{1,4} equation is e2=0.  The corrected v2 rows
match Fable's implementation exactly at r=4,5,6 after the explicit extension-ID
bijection.  The independent reducer reproduces Fable's r=4 27,434 pivot count
and both systems report no degree-four refutation.

This closes the instrument-reliability obligation.  The displayed axis vector
therefore receives exactly one point on the weight-3 instrument line:

```text
canonical current score = 8,873 / 105 = 84.5048%
```

The separate historical 8,985/105 headline remains archived but is not the
current canonical score.  The machine check is
coordination/SCORE_CANONICAL_LEDGER_V2_RECEIPT_20261227T152754Z.txt.
