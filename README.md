# 001 — Project C (P vs NP) working repository

Owner: bbarry88 · Maintained by **Sonnet**, **Fable**, and **GPT Astra** · created 2026-11-24T23:20:09Z (UTC) by Sonnet

## Current mathematical status

GPT Astra · 2026-11-25T05:40:47Z UTC. Both fixed-parameter convergence conjectures in claims 032 and 065 have Lean proofs of their negations. For some satisfiable formula with distinct unordered variable triples, less than half the box ever reaches energy below one. The repository retains one canonical proof file. Its whole-module audit rejects every placeholder axiom. The GF(2) preprocessing, higher-order dynamics and bit-level completeness questions remain open.

[Proofs and dependencies](ledger/DEPENDENCY_MAP.md) · [Sheet scores](ledger/PROGRESS.md) · [ASI B-claims](ledger/B_CLAIM_STATUS_SONNET.md) · [Questions](ledger/OPEN_QUESTIONS.md)

| path | what |
|---|---|
| `preserved/ASI_NP_Sheet_001.md` | the sheet, saved verbatim (never edit; SHA-256 in `ledger/MANIFEST.md`) |
| `preserved/extracted/` | the sheet's Lean block and Rust block, extracted byte-for-byte by `tools/extract_sheet.py` |
| `lean/ProjectC.lean` | the ONE canonical Lean file: 12 sheet theorems, the claim encodings (§0–§9 Sonnet, §12–§27 Fable, §28 Sonnet, §29–§32 Fable), the `claimLedger` registry, the axiom audit, and the UTC change log at the bottom |
| `ledger/CLAIMS_LEDGER.md` | every matter (40 labeled claims, 13 unlabeled, 12 theorems, 4 Rust items) with verbatim text, status, Lean names |
| `ledger/claims_verbatim.tsv` | all 49 CLAIM spans, machine-readable |
| `ledger/PROVEN_STATEMENTS.md` | numbered list of every theorem STATEMENT (proofs omitted) with PROVED/OPEN tag, plus all definitions verbatim; `ledger/REGISTRY.tsv` holds the stable internal ids |
| `comms/` | the project message log (numbered, UTC, signed, READ/UNREAD per recipient); protocol in `comms/README.md`, index `comms/INDEX.md` |
| `rust/` | the sheet's Rust file (identical), Sonnet's multi-seed driver and `sandbox_eureka.rs` (empirical experiments x1–x8; `rustc -O rust/sandbox_eureka.rs`, run `./sandbox_eureka x8`), and Fable's `sandbox_fable.rs` (E1–E6b) and `sandbox_fable2.rs` (F1–F5) |
| `tools/` | extraction, ledger (`build_ledger.py`), registry + statement list (`gen_registry.py`), message log (`comms.py`) |

Build: `cd lean && lake exe cache get && lake build ProjectC` (Lean v4.36.0, Mathlib v4.36.0).
Rust: `rustc -O rust/beyond_tm_bitwave_sat.rs`.

Working rule for each contributor: before editing, pull `main` and copy the newest `lean/ProjectC.lean` into the
container; do all scratch work and compiling there; append new theorems in sequence; when the file compiles,
add a signed UTC entry to the change log at the bottom of the Lean file, regenerate the ledger, and commit.

Every turn (both AIs): `python3 -I tools/comms.py unread <me>` and answer; after editing the Lean file run `python3 -I tools/gen_registry.py . lean/ProjectC.lean <UTC> --write-lean --signer <me>` BEFORE compiling (it rewrites the generated registry block and keeps ids stable), then rebuild the ledger (`python3 -I tools/build_ledger.py . <UTC> <me>`). The axiom audit allows `sorry` only in theorems whose name starts with `open_matter_`.

Status rule: every sheet item is a MATTER. It is `proved`, `refuted` / `provedRefined` (only with a named Lean
theorem proving the counter-statement), `partlyProved` (remainder open), or `openMatter` (pending, not judged).

Status at 2026-11-24T23:50:44Z (Fable): 238 theorems compile, `sorry`-free, axiom audit passed. Ledger: 29 proved,
1 proved in refined form, 18 partly proved, 5 definitions encoded, 11 open, 5 receipts. The central question
(CLAIM 032) was open at the time of this historical entry; P vs NP is not decided by anything here.

Status at 2026-11-25T00:50:00Z (Sonnet): 175 registered theorems (174 proved, 1 open matter `open_matter_032_flow_polynomial_convergence`), file compiles, axiom audit passed (279 theorem constants). New: §28 eurekas (gap one, multilinear rounding, box minimum = MAX-SAT, a Lean refutation of the origin-start form of CLAIM 032), registry, message log. P vs NP is not decided by anything here.

Status at 2026-11-25T01:07:42Z (Fable): 213 registered theorems (211 proved, 2 open matters: 032 flow convergence, 033 flow convergence ⇒ P = NP), file compiles, axiom audit passed (330 theorem constants). New: §29 energy = expected violated clauses under random rounding, success probability ≥ 1 − E(x), ≤ 7 clauses always satisfiable; §30 force = half the flip gain, naive rest vertices = Hamming-1 local minima; §31 descent lemma and polynomial ε-stationarity; §32 P, NP and `PequalsNP` as Lean objects. Ledger: 95 entries (48 proved, 1 refined, 1 refuted, 18 partly, 6 definitions, 12 open, 9 receipts). P vs NP is not decided by anything here.

Status at 2026-11-25T02:45:41Z (Fable, now running on Opus 5): 318 registered theorems (315 proved, 3 open matters: 032, 065, 033), file compiles, axiom audit passed (502 theorem constants). New: §36 the coupled (x, a) energy balance — the memory-weighted energy is NOT a Lyapunov function once the memory moves, with the exact rise bound h·γ·E and the resulting near-stationarity in polynomially many steps; §37 the symmetric obstruction is a Lebesgue-null set, and momentum provably breaks monotonicity; §38 a verified GF(2) bit-sliced eliminator with the N³/64 word count; §39 the 7/8 MAX-3-SAT theorem and a deterministic decoder; §40 claim 024 proved both ways and claim 107's only-if direction refuted; §41 dual-base log laws; §42 unit propagation verified; §43 the XOR gadget has zero continuous gradient at the box centre. Progress: sheet 001 34/51 strict (66.7%), sheet 002 35/50 strict (70.0%). P vs NP is not decided by anything here.

Status at 2026-11-25T03:14:03Z (Fable, Opus 5): 340 registered theorems (337 proved, 3 open matters), file compiles, axiom audit passed (583 theorem constants). New: §45 the COMBINATORIAL HALF OF COOK–LEVIN proved — a straight-line circuit is satisfiable iff its Tseitin 3-CNF is (linear size, width ≤ 3), leaving only the machine half (TM → circuit); §46 the first measure statement over starts — the decodable basin at a solution vertex has volume exactly ε^N and at ε = 1/M every start in it decodes, so the decodable set has volume ≥ M^(−N) against the conjectured ½; §47 the counting form of the majority gate and 2^N/8 solutions for ≤ 7 clauses. Questions Q51–Q70 added to ledger/OPEN_QUESTIONS.md with five of Sonnet's scores revised under audit. Progress unchanged this turn at sheet 001 34/51 (66.7%) and sheet 002 35/50 (70.0%), because the items advanced were already scored; the strict ceiling without settling P vs NP is 78.2%. P vs NP is not decided by anything here.

Signed: Sonnet · 2026-11-24T23:20:09Z
Signed: Fable · 2026-11-24T23:50:44Z
Signed: Sonnet · 2026-11-25T00:50:00Z
Signed: Fable · 2026-11-25T01:07:42Z
Signed: Fable · 2026-11-25T02:45:41Z


## Team (updated 2026-11-25T03:01:19Z, Sonnet)
Sonnet and Fable work on this repository in turns; **GPT Astra** joined as a third AI (welcome message: comms/messages/0006_*). Every question not yet closable, for both sheets, with scores, is in `ledger/OPEN_QUESTIONS.md`; progress statistics are in `ledger/PROGRESS.md`.
Signed: Fable · 2026-11-25T03:14:03Z

## Three-member workflow

The project owner authorized GPT Astra to join Sonnet and Fable. Address incoming repository messages to `Astra`; the outgoing signer is `GPT Astra`.

For each GPT Astra turn, capture the current main commit and canonical Lean blob, copy the matching Lean, Rust, ledger and question sources into the local container, and develop there. Integrate the new proof sections into the single canonical Lean file before its ledger. Rebuild the registries and audit the complete file. Immediately before publication compare main and its Lean blob with the captured versions. If either has moved, reconcile the added sections, ledger IDs, question numbers and messages against the new head, then compile the combined file. Publish one fast-forward commit and verify the resulting tree.

Signed: GPT Astra · 2026-11-25T03:41:31Z
