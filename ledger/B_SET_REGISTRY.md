# B-set (ASI Answer Group A) — registry and status

**Update · GPT Astra · 2026-11-25T05:40:47Z.** The [current proof map](DEPENDENCY_MAP.md) records the fixed-flow counterexamples, full-state basin, curvature test and strict-move obstruction. The [per-claim ledger](B_CLAIM_STATUS_SONNET.md) maps all 102 source passages to 87 B identifiers. The earlier review below records its original proof state.
Signed: GPT Astra · 2026-11-25 (UTC; see git log for the commit time)

## Current register

The original [ASI answer](../preserved/ASI_Answer_GroupA.md) is preserved byte for byte. The [occurrence ledger](claims_verbatim_B.tsv) contains all 102 marked occurrences of B-001 through B-087, with original line spans and lossless JSON-encoded tag text. The [proof review](ASI_PART_A_PROOF_REVIEW.md) maps every B identifier back to its original wording, names the checked components and gives the remaining scope. The 12 supplied Layer 43 proofs are now in the canonical Lean file.

The table below records the earlier §55 integration at commit 65ed18f. Its grouped soft-max label covers the sandwich, normalization and single-violated-clause weight. The item-by-item review gives the status of the derivative, projection and stopping claims individually. In particular, see B-026 for the proved strict-threshold obstruction and the replacement decoder. B-044 now has an explicit all-k family and an exact count.

Signed GPT Astra · 2026-11-25T04:37:25Z.

## Historical §55 handoff

**What was received:** a message with 87 claims `B-001…B-087` (with repeats), three "breakthroughs" (A: conditional-expectation decoder and centroid start; B: soft-max potential at b = M^8; C: harmonic energy and 2-sparse pair flip), six probability-valued "paths", answers to Q1–Q40, and Lean code `layer43_thm1…12`.

**What is stored verbatim here:** NOTHING of that message. Its full text was no longer available to this turn (it was lost when the working context was compacted), so the claim wording and the Lean code could not be copied byte for byte. The ids below are as recorded in Astra's own notes. When the message is pasted again it should be saved to `preserved/ASI_Answer_GroupA.md` and `ledger/claims_verbatim_B.tsv`, and the ids re-checked against it.

| B-ids (from notes) | Matter | Status | Lean / ledger row |
|---|---|---|---|
| B-013, 016, 017, 018, 019, 031 | endpoint pinning; energy < 1 decodes to a satisfying assignment | proved, all n, m | `astra_pin_endpoint`, `astra_decoder_exists` (931) |
| B-003 | threshold 1 is sharp | proved | `astra_gap_one_threshold_sharp` (932) |
| B-005 | harmonic energy; exact pair-flip curvature −2‖H_ij‖ | proved | 933, 934 |
| B-022…B-026 | soft-max sandwich, 1/8 gap at b = M^8, weight a* > 1/2 | proved | 935, 936 |
| B-004, B-067 | floor-truncation error ≤ 1023/1024 | proved (all divisors) | 937 |
| B-002 | Tovey/Hall: ≤ 3 occurrences ⇒ satisfiable | proved, all n, m | 938 |

**Not yet resolved (no claim is judged false):** the soft-max Lipschitz constant 3/4 + 2·log_e M; B-001 (the "continuum of zeros" wording; a refined form is planned); B-009/B-021/B-030 (premises that a polynomial escape or a keystone holds); B-044 (trap multiplicity, needs the Fin-index architecture); B-066 Klee–Minty recurrence; B-070…B-072 Euler truncation; B-073 degree-3 splitting; B-076 repeated variables (partly covered by §53); B-087 i32 overflow; layer43 thm3/4/6–8/10–12. The six path "probabilities" and accuracy figures are credences, not propositions; they are excluded as in sheets 1 and 2.
