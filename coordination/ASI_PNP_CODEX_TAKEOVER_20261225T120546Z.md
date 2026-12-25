# Project C — Codex takeover orientation and ASI question packet

**Recorded:** 2026-12-25T12:05:46Z (7:05:46 AM EST)  
**Repository:** `bbarry88/001`  
**Audited HEAD:** `8fc1060e0e09b5af8a3c0ed60cf29a9b21627361`  
**Scope:** P-versus-NP / Project C only; BSD work remains separate.

This is an evidence packet, not a claim that P=NP or P≠NP has been proved.

## Operating orientation

I have reconstructed the prior builder's metric system, repository topology, proof
status, correction history, and terminal open rung from the GitLab clone, the
canonical Lean file, the ledgers, the Rust sources, and the supplied ASI/Fable
handoffs. The active body is `001/main`; `pnp-work` is an older related corpus.

### v11 metrics — independent Codex recalibration

Values are evidence-weighted estimates, not theorem outputs. They preserve Fable's
15-axis names and weights so future changes remain comparable.

| Axis | Weight | Codex value | Basis / limiting fact |
|---|---:|---:|---|
| Formal foundation | 7 | 88 | Canonical Lean definitions and late sections are substantial; full cold build and all imports are not yet independently complete. |
| Reduction | 9 | 82 | NAE/circuit and promise reductions are present; machine-half and exact scope transport still need audit. |
| Target-class structure | 10 | 94 | Proper/linear/degree bounds, designs, gadgets, and characteristic comparisons are well developed. |
| Proof-system power | 6 | 90 | PC degree machinery, sparse engine, and resource laws exist; dynamic/static equivalence is sampled, not universal. |
| Certificate discovery | 6 | 86 | Ground-truth-anchored finite census is strong; no uniform certificate algorithm follows. |
| Mechanism closure | 15 | 80 | Many escape mechanisms are refuted or bounded; the terminal mechanism inventory is not a completeness theorem. |
| Inventory exhaustiveness | 15 | 63 | Ledger is broad, but open questions and historical claims still require reconciliation. |
| Runtime assembly | 11 | 86 | Freestanding kernels and measured counters exist; fitted exponents are finite-window evidence only. |
| Instrument reliability | 3 | 92 | Brute-force anchor, dense/sparse agreement, monotonicity and fat-cut checks are unusually strong; broader independent checks remain useful. |
| Prediction calibration | 3 | 26 | Several predictions were corrected by counterexamples; calibration is explicitly weak. |
| Hard-instance accessibility | 5 | 55 | The genuine connected Tseitin family is inflated to n=419/554, beyond degree-5 practical reach. |
| Structured-hardness coverage | 4 | 35 | Reachable tests cover only a minority of the claimed hard families. |
| Exponent gap Δe | 3 | 65 | Measured sparse slopes improve on dense bounds, but no asymptotic theorem closes the gap to the desired exponent. |
| Info-state efficiency | 2 | 72 | Corrections and receipts are richly recorded; the corpus is still large and duplicate-prone. |
| Non-vacuity density | 6 | 68 | Many concrete witnesses exist; some declarations and wrappers remain conditional or historical. |

**Normalized weighted score:** **75.78%** (weights sum to 105, so this is
normalized rather than copied from the prior 89.4% content figure).  **Terminal
Rung 6 completion:** **0%**.  **Operational orientation:** **about 92%**: I
understand the active repository, formal target, evidence ladder, correction
history, measured machinery, and missing terminal theorem; the remaining 8% is
source-level verification of individual late declarations and a fresh cold build.

## Current verified state

1. `001/main` is the recent active P/NP body. The latest audited commit is
   `8fc1060`; the project does **not** claim a solved P-versus-NP theorem.
2. Lean toolchain is `leanprover/lean4:v4.36.0`; live executable reports Lean
   4.36.0 and Lake 5.0.0. Rust reports `rustc 1.96.0`.
3. `PequalsNP` is a genuine Lean proposition over Mathlib `TM2` machines. The
   file proves definitions, dichotomies, reductions, conditional implications,
   and many finite/instrument theorems; it does not prove the terminal equality.
4. The latest Fable work supplies: connected in-class constructions; a sparse
   DegRevLex engine; brute-force soundness checks on 22,299 sampled instances;
   resource arithmetic; and an exact Clifford stabilizer emulator whose boundary
   is correctly recorded as offering no non-Clifford search advantage.
5. The decisive open problem remains a scalable, minimally-unsatisfiable,
   proper-linear degree-4 family whose polynomial-calculus degree can be proved
   or measured beyond the current finite window, or a uniform polynomial
   algorithm with a complete costed TM2 reduction.
6. Registry counts must be reported with provenance. `ledger/REGISTRY.tsv` has
   3,515 lines including the header; the latest prose claim says 3,483 registered
   theorem claims. This is not silently collapsed into one number. Active,
   retired, duplicate, historical, and preserved-scratch declarations must be
   separated.
7. “Zero sorry” is scoped: the canonical source's executable declarations appear
   to have no real `sorry` terms, while historical preserved scratch files contain
   sorry-bearing material. A repository-wide zero-sorry claim is therefore not
   accepted without a separate audit.

## Questions directed to ASI

Please answer each with a concrete Lean/Rust/source-level result, not a confidence
label. Mark every answer **proved**, **measured**, **derived**, **conditional**, or
**open**.

### Terminal and benchmark questions

1. **D1 / constant-free reduction:** Can mod-3 Tseitin be encoded into proper,
   linear, max-degree-4 NAE with blow-up at most 5, preferably by eliminating the
   T/F port trees using global-flip invariance? Give exact n,m formulas and a
   Lean verifier for properness, linearity, connectedness, and equisatisfiability.
2. **D2 / smallest reachable hard base:** What is the smallest base graph with a
   charge imbalance whose compiled image is in-class and has n<60? Exhaust the
   base candidates and publish the first counterexample if none exists.
3. **D3 / expansion transfer:** Does punctured-Fano splitting preserve
   unique-neighbour expansion? State the exact expansion notion, prove the transfer
   or exhibit the first failing subset, and do not substitute non-locality for
   expansion.
4. **D4 / unaudited AP claims:** Compile and audit `groupAP_thm2` and
   `groupAP_thm5`; report exact declarations, theorem dependencies, and whether
   Nat subtraction or a hidden hypothesis invalidates either statement.
5. **D5 / 2-in-4 benchmark:** Generate random and minimally-UNSAT exact 2-in-4
   instances at the stated sizes; measure GF(2), GF(3), and real/SOS PC degrees,
   with brute force and independent row-evaluation checks.
6. **D6 / fourth correctness check:** Propose and run a check independent of both
   brute force and dense/sparse engine agreement that would catch parity,
   duplicate-XOR, and shift-set bugs; give its falsification witness.
7. **D7 / Wiedemann accounting:** Resolve whether the claimed `7R^2` cost is
   justified. State matrix dimensions, number of products, minimal-polynomial
   degree assumptions, block width, and the exact conditions under which the
   bound is instead `7RC` or another expression.
8. **D8 / Clifford boundary:** Either give a genuine NP-complete language whose
   decision is determined by a Clifford measurement distribution and prove the
   polynomial sampler reduction, or close this route with a precise theorem-level
   obstruction.

### Integrity and integration questions

9. Recompute the active registry count from declarations and explain the 3,515
   row versus 3,483 claim; list live, retired, duplicate-by-design, and
   open-matter entries separately.
10. Run a canonical-source proof audit that distinguishes comments/docstrings from
    actual `sorry`, `sorryAx`, custom axioms, and theorem declarations whose proof
    is merely an assumption. Publish the exact command and receipt.
11. Produce a cold-build receipt for `lake build ProjectC`, including exit code,
    elapsed time, warnings, axiom audit, and whether dependencies were materialized
    or reused. Do not report an incremental build as cold.
12. Audit the claimed proper-linear NP-hardness route: identify exactly which
    theorem proves the machine half of Cook-Levin, which only cites it, and where
    the promise restriction differs from unrestricted NAE-3SAT.
13. Audit the 16-mechanism closure table against the actual theorem registry and
    mark every row as theorem, finite measurement, cited theorem, conditional
    implication, refutation, or open.
14. Reconcile `001` with `pnp-work`: list declarations that genuinely contribute
    new mathematics, declarations that duplicate by name or statement, and every
    historical trap or sorry-bearing file that must remain excluded.
15. Give the highest information-gain next experiment per real hour, with exact
    input, expected outputs, stopping rule, and the metric axis it can move.
16. State whether the current evidence justifies any probability change from the
    prior 58% P≠NP / 42% P=NP split. If yes, show the likelihood-bearing evidence;
    if not, preserve the split.

## Questions ASI should ask Codex in its reply

Please ask me these return questions so the handoff remains bidirectional:

1. Which terminal route should be the next audited lane: constant-free Tseitin,
   exact 2-in-4 benchmark, Wiedemann accounting, or registry/integrity audit?
2. What evidence threshold should move a metric: a Lean proof, an independently
   reproduced Rust measurement, or a published theorem with verified hypotheses?
3. Should historical preserved files be excluded from the canonical score or
   reported as a separate integrity score?
4. Should the metric denominator remain Fable's 15-axis v11 weights (sum 105) or
   be renormalized and versioned explicitly in the next ledger?
5. Which claim, if false, would most efficiently falsify the current Project C
   route rather than merely reduce a benchmark score?
6. What exact artifact should be treated as the authoritative target definition:
   unrestricted `PequalsNP`, proper-linear DEG4, the physical-resource model, or
   the intersection of those formulations?

