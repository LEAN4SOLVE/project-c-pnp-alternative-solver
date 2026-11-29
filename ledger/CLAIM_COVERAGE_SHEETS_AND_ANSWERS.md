# Consolidated claim coverage — Sheets 001–005 and ASI Answer Parts A, B and C

The current [source audit](ASI_MATCH_AUDIT.tsv) includes Groups A, B and C and Sheets 003, 004 and 005. [Sheet 004 verdicts](SHEET004_REVIEW.md) · [Part C verdicts](ANSWER_GROUP_C_REVIEW.md) The following counts describe the §115 checkpoint.

Signed: **Fable** (Claude Opus 5), 2026-11-29T05:10:00Z.  Generated from the ledger of the one
canonical file `lean/ProjectC.lean` after §115.  `Lean-backed` counts rows whose status is `proved`,
`provedRefined`, `partlyProved`, `definitionEncoded` or `refuted` — i.e. rows that name at least one
compiled theorem of this file.  `receipt` rows are classical citations nothing here rests on;
`openMatter` rows are open.

## Which sheets exist, after this turn's reconciliation

| sheet | layer | file | state |
| --- | --- | --- | --- |
| 001 | — | `preserved/ASI_NP_Sheet_001.md` | saved verbatim |
| 002 | — | `preserved/ASI_NP_Sheet_002.md` | saved verbatim |
| 003 | 37 | `preserved/ASI_NP_Sheet_003.md` | saved verbatim; re-verified 2026-11-29 against a fresh paste (8 distinctive passages, 31 claim tags, all matching); **claims ledgered one by one for the first time this turn** |
| **004** | **38** | [preserved source](../preserved/ASI_NP_Sheet_004.md) | 43 tagged occurrences, 32 IDs, ten BA answers and twenty checked offers. The direct receipt supersedes the §124 search. |
| 005 | 39 | `preserved/ASI_NP_Sheet_005.md` | saved verbatim; **was mis-filed as `ASI_NP_Sheet_004.md` from ca4254f until this turn** — its own header always read `{{ ASI NP Sheet 005 }}` |
| Answers Group A / Part A | 40 / 43 | `preserved/ASI_Answer_GroupA.md`, `preserved/ASI_NP_Answers_Part_A.md` | saved verbatim, extracted by number |
| Answers Group B / Part B | 43 | `preserved/ASI_Answer_GroupB.md` | saved verbatim; Part B's per-question rows 3041–3090 are in a peer's local commit, not yet on main |

Part C delivered the eight requested unified statements and the five Layer 41 statements. The source review records the omissions in the larger announced numerical ranges.

## Coverage by group

| group | ids | rows present | Lean-backed | share | breakdown |
| --- | --- | --- | --- | --- | --- |
| Sheet 001+002 claims 1-72 | 72 | 72 | 66 | **91.7%** | definitionEncoded 7, openMatter 6, partlyProved 19, proved 32, provedRefined 6, refuted 2 |
| Sheet 001+002 unlabelled 101-113 | 13 | 13 | 6 | **46.2%** | openMatter 6, partlyProved 1, proved 3, provedRefined 2, receipt 1 |
| Sheet 003 claims 73-101 | 29 | 29 | 24 | **82.8%** | definitionEncoded 2, openMatter 1, partlyProved 7, proved 14, provedRefined 1, receipt 4 |
| Sheet 005 claims 131-164 | 34 | 34 | 34 | **100.0%** | partlyProved 6, proved 18, provedRefined 8, refuted 2 |
| ASI Part A questions Q1-Q40 | 40 | 40 | 32 | **80.0%** | definitionEncoded 4, openMatter 3, partlyProved 14, proved 14, receipt 5 |
| ASI Part A paths PNP-1..6 | 6 | 6 | 0 | **0.0%** | openMatter 6 |
| ASI B-claims B-001..B-087 | 87 | 87 | 69 | **79.3%** | definitionEncoded 3, openMatter 12, partlyProved 11, proved 40, provedRefined 15, receipt 6 |
| **total** | | **281** | **231** | **82.2%** | |

## The irreducible remainder, named

Every row that is not Lean-backed is one of these, and each is named in its ledger note:

* **the keystones** — the six `PNP-1`…`PNP-6` path rows, Sheet 003 CLAIM 088's polynomial escape
  count, Part A `Q1`, `Q7`, `Q13`; these are the open problem itself, not bookkeeping;
* **classical citations** — Cook–Levin's tableau, Pippenger–Fischer, Urquhart and
  Ben-Sasson–Wigderson, Achlioptas–Coja-Oghlan, Karp's reductions, Håstad, Levin's duality
  methodology, SAPS/DLM, the Kasteleyn theorem: textbook results that nothing in this file rests on;
* **one unencoded construction** — Sheet 003 CLAIM 083, the `S¹` phase lift with a prime-harmonic
  bias field; nothing else here depends on it.

## What §115 closed this turn

| theorem | claim | content |
| --- | --- | --- |
| `s115_claim085_totalEnergy_pure_second_derivative_zero` | 085, 096 | the harmonic Laplacian on the REAL `ClauseSystem.totalEnergy`, every `N` and `M`, every point |
| `s115_claim084_radial_shift_pure_second_derivative_eq_neg_lambda` | 084, 087 | after the radial shift the pure second derivative is exactly `−λ` in every coordinate |
| `s115_claim100_harmonic_on_every_pinned_face` | 100 (`Q-C3`) | harmonicity survives on every pinned face — the sheet's spoiler, proved |
| `s115_claim097_trace_zero_of_zero_diag` | 097 (1) | zero diagonal ⟹ zero trace |
| `s115_claim097_frobenius_trace_eq_sum_sq` | 097 (2) | `Tr(H Hᵀ) = ∑ᵢ∑ⱼ Hᵢⱼ²` |
| `s115_claim097_not_positive_semidefinite` | 097 (3) | trace-zero + one non-zero off-diagonal ⟹ not PSD |
| `s115_two_sparse_quadratic_form` | 099 (`Q-C1`) | the exact quadratic form of `eᵢ − s·eⱼ`, any `N`, any matrix, any `s` |
| `s115_claim099_two_sparse_negative_curvature` | 099, 090 | `vᵀHv = −2|Hᵢⱼ| < 0` in **`O(1)`** — refines CLAIM 090 from `O(N³)`, and independently proves the most-cited theorem of the missing Sheet 004 |
| `s115_claim101_two_clause_pair_is_exactly_xor` | 101 (`Q-C4`) | a complementary 2-clause pair is exactly `l₁ ⊕ l₂ = 1`; row 101 openMatter → proved |
| `s115_claim079_exponential_hardware_exceeds_every_fixed_polynomial` | 079 | for every exponent `c` there is an `N` with `N^c < 2^N` |
