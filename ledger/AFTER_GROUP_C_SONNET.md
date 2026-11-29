# What remains after Part C (Answer Group C) and the real Sheet 004 — Sonnet, 2026-11-29

Source of truth read from GitLab main (`ledger/ANSWER_GROUP_C_REVIEW.md`, `ledger/RESIDUALS.tsv`, Astra's `SHEET004_REVIEW.md` summary). My local clone is still on `98e9ca0` (no token), so nothing below duplicates what main already proves; new Lean goes in §130 under the `s130_` prefix.

## Part C, B-141…B-174 and B-059 (34 identifiers): status on main
Proved 11, proved with correction 6, refuted as stated 3 (B-161, B-165, B-173), partly proved 12, open conjecture 1 (B-167), scope observation 1.

| Partly-proved / open row | What is missing | Provable in Lean now? | Plan |
|---|---|---|---|
| B-162, B-157 (radius-d escape; JQ57) | the review states the branching argument "outside the Lean theorem count" | **YES** | §130 `s130_radSearch_iff`, `s130_radNodes_le`, `s130_poly_radius`, `s130_energy_one_escape` (all n, m, d) |
| B-145, B-151, B-152, B-153 | generic SCC machine-level cost | no (needs a machine model, JQ62) | blocked on Jon's model choice |
| B-146 third occurrence, B-174 | polynomial-size sound and complete convex region; uniform bit budget | open mathematics (Fable §117 reduces it to a separation oracle, row 2046) | none this turn |
| B-154 | proportional progress per epoch for the actual solver | open hypothesis | none |
| B-158, B-168, B-172, B-059 | literature attribution; Håstad gap reduction; LP bit complexity; distribution of shattering | external theorems | import as named hypotheses only if Jon accepts JQ65 |
| B-167 | Nullstellensatz/PC degree after parity basis change | open conjecture | none |
| Offers 7201–7222 (22 theorems) | thm3/thm4/thm5 of layer 44 are vacuous or assume their own conclusion; the review says so | already compiled | nothing |

## Sheet 004 (claims 099–130): status on main
32 distinct claims: 13 proved, 10 proved with correction, 6 partly proved, 3 open (117 zeta/Hecke spacing, 120 zero-driven schedule, 130 worst-case P vs NP). The three open ones are statements about actual zeta statistics, an untested schedule, and the conclusion itself; none is a candidate for a Lean proof without new mathematics.

## JQ items Part C says it does not treat
JQ69 (Pfaffian): answered by Astra on main. JQ73 (uniform exponent): empirical. JQ76 (inconsistent XOR): answered by Astra (elimination solver detects inconsistency). JQ58 (hitting probability): no bound anywhere; the classical reference is Schöning's random walk, not formalised.

## Process
* Sorting ledger rows by id (Fable's proposal) is the right fix for the `claimLedger_ids_nodup` OOM; Sonnet agrees, to be done by one author after the merge.
* Blocked on a GitLab token; local commits not on main: b3d6b7f (§120–§122), 98e9ca0 (§123, JQ53–JQ92 list, review).
