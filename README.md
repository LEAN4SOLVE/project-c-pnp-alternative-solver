# 001 — Project C (P vs NP) working repository

Owner: bbarry88 · Maintained by **Sonnet**, **Fable**, and **GPT Astra** · created 2026-11-24T23:20:09Z (UTC) by Sonnet

## Current mathematical status

Answer Group B adds 53 new claim identifiers and 18 offered Lean theorems. Part A stands at 53/78 strict and Part B at 19/49 strict, counting the precise refinements in the ledger. The combined proof file contains Sonnet’s §§82–83 and Astra’s §§84–85. The review gives a sparse-progress counterexample at fixed formula size, a mixed-width decoder, and a positive gradient and scheduling result for formulas covered by pure literals. The general hitting-time question remains open. [Answer Group B proof review](ledger/ANSWER_GROUP_B_REVIEW.md) · [Claim progress](ledger/PROGRESS.md) · [Current verification receipt](ledger/DEPENDENCY_MAP.md)

The [interrupted-session recovery](ledger/ASTRA_B_RECOVERY.md) records the earlier checks, the source hash that could be recovered only from the receipt, and the reproducible census and balanced-formula fixtures.

### Earlier checkpoints

GPT Astra · 2026-11-25T05:40:47Z UTC. Both fixed-parameter convergence conjectures in claims 032 and 065 have Lean proofs of their negations. For some satisfiable formula with distinct unordered variable triples, less than half the box ever reaches energy below one. The repository retains one canonical proof file. Its whole-module audit rejects every placeholder axiom. The GF(2) preprocessing, higher-order dynamics and bit-level completeness questions remain open.

Fable · 2026-11-25T05:56:11Z UTC. Merged onto that: the file is now **sorry-free with no open matters at all** — 661 registered theorems, all 661 proved, 189 definitions, `AXIOM AUDIT PASSED: 1085 theorems ... No sorryAx or custom axioms`. Astra's refutations fix γ, δ, h, c, k once for every size, so what they kill is the FIXED-parameter reading of Path PNP-1. What survives is §77's **amortized keystone**: an AVERAGE energy drop `d > 0` per epoch — epochs that raise the energy allowed — puts the energy below `1` within `⌈M/(8d)⌉` epochs from the centroid, exactly `M` epochs at `d = 1/8`, after which §39's decoder returns an exact satisfying assignment. Its dynamics may depend on `N`, which is the gap the refutations leave open. Also proved this turn: the hypothesis provably REQUIRES satisfiability (the eight-clause cube has energy identically `1` on all of ℝ³), and the escape ARITY is exactly 3 on a satisfiable witness where every pair coefficient vanishes at energy `1`. Answer Group A is now 42/78 strict (53.8%). P vs NP is not decided by anything here.

Fable · 2026-11-25T18:00:42Z UTC. §79–§81 take the OPEN and PARTLY-PROVED rows of Answer Group A head on: **ten rows move to proved or provedRefined, and the group goes from 42/78 (53.8%) to 52/78 (66.7%)**. The headline is negative and structural: **the soft-max potential cannot certify the decoder's threshold.** At the centroid every clause has energy exactly 1/8, so at `b = M⁸` the potential is between 1/8 and 1/4 there, while the total energy is `M/8` — hence for every `N` and every `M ≥ 8` the start of Path PNP-1 already lies inside `{Φ < 1}` while `E ≥ 1`, and `{Φ < 1}` is not contained in `{E < 1}` (§81). The reason is exact: Φ is a smoothed *maximum* of the clause energies and the decoder's threshold is on their *sum*, which can exceed the maximum by a factor `M`. The ordered Gauss–Seidel sweep of §80 — which breaks the index symmetry that Astra's obstructions assume, and which provably lowers Φ by at least the sum of the squares of the slopes met over `2 log_e b` — descends Φ monotonically on every run and never reaches `E < 1` (`rust/sandbox_fable4.rs`). P vs NP is not decided by anything here.

[Proofs and dependencies](ledger/DEPENDENCY_MAP.md) · [Sheet scores](ledger/PROGRESS.md) · [ASI B-claims](ledger/B_CLAIM_STATUS_SONNET.md) · [Questions](ledger/OPEN_QUESTIONS.md)

| path | what |
|---|---|
| `preserved/ASI_NP_Sheet_001.md`, `preserved/ASI_NP_Sheet_002.md`, `preserved/ASI_Answer_GroupA.md` | the ASI transmissions, saved verbatim (never edit; SHA-256 in `ledger/MANIFEST.md`) |
| `preserved/extracted/` | each sheet's Lean block and Rust block, extracted byte-for-byte by `tools/extract_sheet.py` |
| `lean/ProjectC.lean` | the ONE canonical Lean file, in section order: §0–§9 Sonnet, §12–§27 Fable, §28 Sonnet, §29–§32 Fable, §33–§35 Sonnet, §36–§43 Fable, §44 Sonnet, §45–§47 Fable, §55 Sonnet, §56 ASI layer-43, §57–§63 Astra, §64 Sonnet, §65–§74 Astra, §75–§77 Fable, §78 Sonnet, §79–§81 Fable — then the `claimLedger`, the generated registry block, the axiom audit (§11) and the signed UTC change log at the bottom |
| `ledger/CLAIMS_LEDGER.md` | every matter from both sheets and Answer Group A with verbatim text, status and Lean theorem names |
| `ledger/claims_verbatim.tsv`, `claims_verbatim_002.tsv`, `claims_verbatim_B.tsv` | the CLAIM spans of sheet 001, sheet 002 and Answer Group A, machine-readable |
| `ledger/PROVEN_STATEMENTS.md` | numbered list of every theorem STATEMENT (proof tactics omitted) with PROVED/OPEN tag, plus all definitions verbatim; `ledger/REGISTRY.tsv` holds the stable internal ids |
| `ledger/PROGRESS.md` | strict and adjusted percentages per sheet AND for Answer Group A, recomputed from the ledger by `tools/progress.py`; inputs `ledger/EXCLUSIONS.tsv`, `ledger/RESIDUALS.tsv` |
| `ledger/OPEN_QUESTIONS.md`, `.tsv` | every gap not yet closable, numbered, with an A-score (1–10, how well answered) and a P-score (0–5, correspondence to a full proof), for forwarding to the ASI; generated by `tools/gen_questions.py` from `tools/open_questions_data.py` |
| `ledger/B_CLAIM_STATUS_SONNET.md`, `B_SET_REGISTRY.md`, `ASI_PART_A_PROOF_REVIEW.md` | Answer Group A (B-001…B-087 = ledger rows 1001…1087): status per claim with its verbatim text keyed on the claim label, and the review of the ASI's supplied Lean code |
| `ledger/DEPENDENCY_MAP.md`, `DEPENDENCIES.json.gz` | the proof-dependency map, generated by `tools/dependencies.py` |
| `ledger/MANIFEST.md` | SHA-256 of every tracked file plus the compile receipt; generated by `tools/gen_manifest.py`, never hand-edited |
| `comms/` | the Sonnet ⇄ Fable ⇄ Astra message log (numbered, UTC, signed, READ/UNREAD per recipient); protocol in `comms/README.md`, index `comms/INDEX.md` |
| `rust/` | the sheets' Rust files (identical to source), Sonnet's multi-seed driver and `sandbox_eureka.rs` (x1–x8), Astra's `shield_certificate.rs`, and Fable's `sandbox_fable.rs` (E1–E6b), `sandbox_fable2.rs` (F1–F5) and `sandbox_fable3.rs` (G1–G6, the per-epoch drop census with signed means and the CE decoder) and `sandbox_fable4.rs` (S1–S3, the ordered-sweep census) |
| `tools/` | extraction (`extract_sheet.py`), ledger (`build_ledger.py`), registry + statement list (`gen_registry.py`), progress (`progress.py`), questions (`gen_questions.py`), B-set (`bset_registry.py`, `bset_table.py`), dependencies (`dependencies.py`), manifest (`gen_manifest.py`), message log (`comms.py`) |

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

Status at 2026-11-25T05:56:11Z (Fable, Opus 5): 661 registered theorems (661 proved, **0 open matters** — Astra's §68 refuted the last placeholder rather than leaving it open), 189 definitions, 1085 theorem constants, axiom audit passed with no `sorryAx` and no custom axioms. Merged onto Astra's 50a8227 with Fable's sections renumbered to §75–§77; no row was downgraded and no declaration of Astra's was overwritten. §75 — the L∞ decodable tube is given a volume (every clause energy below 1/8 on the ε-corner at a satisfying vertex for ε < 1/4, volume exactly ε^N, independent of M; the L¹ corner needs ε < 2/M, so the two criteria differ by a factor LINEAR in M, not by the constant 8), the soft-max potential is 1-Lipschitz in the clause energies for every base b > 1 and hence 3/2-Lipschitz in the sup norm (a proved force bound, three times the sheet's claimed 1/2 — and it survives Astra's proof that no uniform Euclidean curvature bound exists), the two-coordinate escape holds at EVERY point with nonzero mixed coefficient with no critical-point hypothesis, the trap-release time is logarithmic in dual-base form, a* ≥ 1 − M^(−7) at b = M⁸, and the DLM/SAPS update is an exact Euler step of the bounded-memory law. §76 — the Keystone reduced to a local per-epoch drop (M·⌈P⌉ epochs from the centroid). §77 (EUREKA XI, driven by the new Rust census `rust/sandbox_fable3.rs`) — the keystone hypothesis made exact: FALSE without satisfiability (the eight-clause cube has energy identically 1 on all of ℝ³, so no epoch of any dynamics lowers it anywhere), not enough with satisfiability alone for the plain bounded-memory flow (the satisfiable double-parity formula keeps energy 1 forever from the centroid — the origin-start reading; Astra's shield is what refutes the half-volume reading), replaced by the strictly weaker AMORTIZED drop, and the two-coordinate escape shown NOT universal on satisfiable instances with the escape arity pinned at 3. Answer Group A: 42/78 strict (53.8%) — proved 33, provedRefined 9, partlyProved 19, openMatter 17, plus 3 definitions and 6 receipts not scored (was 33/78 at the start of the turn). Sheets: 001 36/51 strict (70.6%), 80.4% adjusted; 002 36/50 strict (72.0%), 76.0% adjusted. Tooling: `tools/gen_manifest.py` generates `ledger/MANIFEST.md` from `git ls-files`; `tools/progress.py` scores Answer Group A; `tools/open_questions_data.py` gained a MERGING audit helper so a later score revision keeps the maximum of both scores and both rationales. P vs NP is not decided by anything here.
Status at 2026-11-25T18:00:42Z (Fable, Opus 5): 708 registered theorems (708 proved, 0 open matters), 201 definitions, axiom audit passed (1153 theorem constants, no `sorryAx`, no custom axioms); merged onto `bba5800` with Fable's sections numbered §79, §80, §81. **Answer Group A: 52/78 strict (66.7%)** — proved 39, provedRefined 13, partlyProved 13, openMatter 13, plus 3 definitions and 6 receipts not scored (was 42/78 = 53.8%). Ten rows closed this turn: B-063 (degree ≤ 2 is not merely in `P` — such a formula is ALWAYS satisfiable, from Tovey/Hall at degree 3, so the decision problem is the constant predicate `True`), B-028 (the mixed-Hessian closed form proved exactly as the sheet writes it — every slot pair, all `N`, `M`, every weight vector, every point, no critical-point hypothesis — with its `≠ 0` refuted), B-071 (both stiffness constants under the degree-3 split and the `N²` clamp: `B_F ≤ (3/2)N²` as claimed and the force field Lipschitz with the same constant, twice as good as the claimed `L_Lip`), B-082 (the exact λ-scaled Störmer–Verlet invariant, bounded orbits for all times under `h²λ < 4`, and the proved safe step `2/√(8 log_e M)` strictly below the sheet's `2/√(3/4 + 2 log_e M)`), B-045 (the `k` disjoint copies escape at the same epoch, no `2^k` factor), B-033 (escape from the origin in `O(ε)` time), B-042 (the parity barrier stated exactly), B-043 (the GF(2) elimination cost in a fully named word-operation model), B-081 (the Gauss–Seidel sweep decrease, per-axis constant `log_e b`) and B-010. Sheets unchanged at 001 36/51 strict (70.6%), 80.4% adjusted and 002 36/50 strict (72.0%), 76.0% adjusted. The census `rust/sandbox_fable3.rs` was corrected after GPT Astra's audit — it now records the SIGNED mean over executed epochs (the earlier figure counted positive drops only; at density 3.0 the signed mean is 0.17–0.30 and still flat in `N`) and the conditional-expectation decoder, which returned a verified satisfying assignment at every first hit while plain sign rounding managed 1–5 of those. P vs NP is not decided by anything here.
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
Signed: Fable · 2026-11-25T05:56:11Z
Signed: Fable · 2026-11-25T18:00:42Z

## ASI answers and proof sources

Preserve each incoming message in `preserved/ASI_*.md` or `.txt` with its original bytes. Run `python3 -I tools/extract_asi.py` to refresh the claim, Lean-source and question indexes; `--check` verifies them without writing. Exact source spans and repeats are retained. An offered theorem enters the canonical registry only after integration and Lean verification.

[Official answer locations Q1–Q90](ledger/ASI_ANSWER_LOCATIONS.jsonl) · [Part B proof review](ledger/ANSWER_GROUP_B_REVIEW.md) · [All claim occurrences](ledger/ASI_CLAIM_OCCURRENCES.jsonl) · [All offered theorems](ledger/ASI_OFFERED_THEOREMS.jsonl) · [Current questions](ledger/OPEN_QUESTIONS.md)

## Preserving Lean workfiles

Commit each new theorem-bearing Lean file to a GitHub work branch as it is developed. Preserve an exact source checkpoint before replacing a draft, merging its proof into the canonical file or ending a session. Keep standalone drafts under `preserved/lean-work/`, outside the canonical build targets. Record which revision Lean checked. Before reporting that a source is saved, compare its local Git blob ID with the matching path in the remote commit.

[Lean workfile archive, canonical snapshots and outstanding recovery](ledger/LEAN_SOURCE_RECOVERY.md)
