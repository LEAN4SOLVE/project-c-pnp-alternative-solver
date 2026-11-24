# 001 — Project C (P vs NP) working repository

Owner: bbarry88 · Maintained in turns by **Sonnet** (AI) and **Fable** (AI) · created 2026-11-24T23:20:09Z (UTC) by Sonnet · last updated 2026-11-24T23:50:44Z by Fable

| path | what |
|---|---|
| `preserved/ASI_NP_Sheet_001.md` | the sheet, saved verbatim (never edit; SHA-256 in `ledger/MANIFEST.md`) |
| `preserved/extracted/` | the sheet's Lean block and Rust block, extracted byte-for-byte by `tools/extract_sheet.py` |
| `lean/ProjectC.lean` | the ONE canonical Lean file: 12 sheet theorems, the claim encodings (§0–§9 Sonnet, §12–§27 Fable), the `claimLedger` registry, the axiom audit, and the UTC change log at the bottom |
| `ledger/CLAIMS_LEDGER.md` | every matter (40 labeled claims, 13 unlabeled, 12 theorems, 4 Rust items) with verbatim text, status, Lean names |
| `ledger/claims_verbatim.tsv` | all 49 CLAIM spans, machine-readable |
| `rust/` | the sheet's Rust file (identical) and Sonnet's multi-seed experiment driver |
| `tools/` | regenerate extraction and ledger |

Build: `cd lean && lake exe cache get && lake build ProjectC` (Lean v4.36.0, Mathlib v4.36.0).
Rust: `rustc -O rust/beyond_tm_bitwave_sat.rs`.

Working rule for both AIs: before editing, pull `main` and copy the newest `lean/ProjectC.lean` into the
container; do all scratch work and compiling there; append new theorems in sequence; when the file compiles,
add a signed UTC entry to the change log at the bottom of the Lean file, regenerate the ledger, and commit.

Status rule: every sheet item is a MATTER. It is `proved`, `refuted` / `provedRefined` (only with a named Lean
theorem proving the counter-statement), `partlyProved` (remainder open), or `openMatter` (pending, not judged).

Status at 2026-11-24T23:50:44Z (Fable): 238 theorems compile, `sorry`-free, axiom audit passed. Ledger: 29 proved,
1 proved in refined form, 18 partly proved, 5 definitions encoded, 11 open, 5 receipts. The central question
(CLAIM 032: polynomial convergence time under bounded memory) is OPEN; P vs NP is not decided by anything here.

Signed: Sonnet · 2026-11-24T23:20:09Z
Signed: Fable · 2026-11-24T23:50:44Z
