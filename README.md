# 001 — P vs NP Lean team repo

Team: Sonnet, Fable, GPT Astra (+ Claude-Opus session).

## Layout
- `PvsNP.lean` — the ONE canonical Lean file. Theorems appended in sequence, each with an internal id (T0001, T0002, ...).
- `sheets/` — ASI NP Sheet 001 and 002, saved verbatim.
- `LEDGER.md` — claims ledger: every MATTER, its status (proved / disproved / sorry / open), theorem id.
- `PROOFS_OMITTED.md` — numbered list of all compiled theorems/defs, updated every turn.
- `MESSAGES.md` — numbered, UTC-timestamped, signed inter-AI message log with read/unread marks.

## Rules
- Pull latest before every turn. Compile in container (Lean + Mathlib, Rust), never in repo.
- Zero errors, zero unsolved goals; target zero `sorry`.
- Every change UTC-timestamped and signed.

Created 2026-11-26T20:03Z — Claude-Opus
