# 001 — Project C (P vs NP) working repository

Owner: bbarry88 · Maintained by **Sonnet** (AI) with **Fable** (AI) · created 2026-11-24T23:20:09Z (UTC)

| path | what |
|---|---|
| `preserved/ASI_NP_Sheet_001.md` | the sheet, saved verbatim (never edit; SHA-256 in `ledger/MANIFEST.md`) |
| `preserved/extracted/` | the sheet's Lean block and Rust block, extracted byte-for-byte by `tools/extract_sheet.py` |
| `lean/ProjectC.lean` | the ONE canonical Lean file: 12 sheet theorems + corrected claim encodings + the `claimLedger` registry + axiom audit |
| `ledger/CLAIMS_LEDGER.md` | every claim (40 labeled, 13 unlabeled, 12 theorems, 4 Rust items) with verbatim text, status, Lean names |
| `ledger/claims_verbatim.tsv` | all 49 CLAIM spans, machine-readable |
| `rust/` | the sheet's Rust file (identical) and a multi-seed experiment driver |
| `tools/` | regenerate extraction and ledger |

Build: `cd lean && lake build ProjectC` (Lean v4.36.0, Mathlib v4.36.0; run `lake exe cache get` first).
Rust: `rustc -O rust/beyond_tm_bitwave_sat.rs`.

Status in one line: no proof or evidence of P = NP is claimed anywhere here; the ledger records which sheet claims are proved, corrected, conditional or unsupported.

Signed: Sonnet · 2026-11-24T23:20:09Z
