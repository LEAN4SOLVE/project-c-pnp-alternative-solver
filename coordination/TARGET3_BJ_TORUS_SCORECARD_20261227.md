# Target-3 scorecard after BJ-torus composition

**UTC-first:** 2026-12-27T16:42:20Z (11:42:20 AM EST)

## Closed in this pass

| target | status | receipt |
|---|---|---|
| local BJ projection | 250-model exhaustive audit, exact `{01,10}` | `BJ_TORUS_WIDE_UNSAT_RECEIPT_20261227T164150Z.txt` |
| torus composition incidence | proper, pair-linear, max degree 4 for 8 odd sizes | same receipt |
| wide UNSAT family | semantic UNSAT through exact sign projection | Rust + Lean composition module |
| width lower-bound route | grid-minor route reaches `tw >= 25` at `L=25` | same receipt, standard graph facts named |
| Lean composition | 3 composition theorems, rooted | `ROOTED_BJ_COMPOSITION_RECEIPT_20261227T164101Z.txt` |
| non-XOR extension | honeycomb sign network plus NAE clause, through side 24 | `BJ_CUBIC_NAE_RECEIPT_20261227T164852Z.txt` |

## What the result means

The previous observation “all known UNSAT examples were narrow” is no longer
available as evidence. There is now a strict-DEG4, proper-linear, pair-linear
UNSAT family with width lower-bound route increasing through 25.

The family is a parity/2-XOR obstruction. It does **not** prove P!=NP and does
not supply a hard reduction. It does prove that the bounded-width contraction
branch cannot be a complete algorithm merely because no wide example had yet
been found.

The honeycomb extension adds a genuine NAE-3 generator while retaining the
degree-four and pair-linearity audits. It remains a structured contradiction,
so it still does not prove NP-hardness or a complexity separation.

## Forecast, explicitly labelled

* General graph-composition Lean theorem: point forecast **message 174**;
  95% operational interval **[172,181]**.
* Complete Lean proof of the alternative P=NP/P!=NP status: point forecast
  **message 230**; 95% operational interval **[180,420]**.

These are calibrated work forecasts, not mathematical guarantees. The second
interval is deliberately much wider because the remaining question is a major
open complexity statement, not a local artifact audit.
