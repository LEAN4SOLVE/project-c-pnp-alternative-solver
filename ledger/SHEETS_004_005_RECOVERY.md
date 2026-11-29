# Reconstruction of Sheets 004 and 005 from surviving references

## Layer 38 received

The user supplied the 49,313-byte Layer 38 transmission after the Part C checkpoint. Commit `35c0af2` preserves its bytes, 43 claim occurrences and one Lean block. Sheet 005 remains the distinct Layer 39 transmission. The search history below describes the repository before receipt. [Current Sheet 004 review](SHEET004_REVIEW.md) · [Archived pre-receipt note](../preserved/history/Sheet004_pre_receipt_note.md)

## GitLab search at the Part C checkpoint

The authenticated project advertised two branches (`main` and `recovery/message-15-excerpt`) and zero tags. Before adding Part C, the local object store contained 71 commits, 401 trees and 838 blobs. The search included objects outside branch history, archive contents (nine gzip blobs), and every historical path. No original Layer 38 sheet, original `pnp_rh_qudit_thm*` declaration, or unique Layer 38 claim-tag match was located. Across historical blobs the explicit numbered references found were 1, 2, 3, 8, 15 and 17. The scan included the nine gzip objects, and found no LFS pointer, gitlink or other recognized archive containing the source. Independently restated consequences are present. GitLab returned 404 for the reported peer commit `b3d6b7f`. Its project lists of merge requests, issues, releases, wiki pages, snippets, packages, CI jobs and pipelines were empty.

At `ca4254f`, the file named `preserved/ASI_NP_Sheet_004.md` begins with an editorial provenance comment. After that comment, its 52,297 bytes match the current Sheet 005 payload exactly (SHA-256 `8249152eb2f1991bd6d1fa08d09774a6344ab8459bb14f77daf42e587a6fff22`). Its own header identifies it as Sheet 005. The comments differ between the two files. Sonnet reported receiving and saving the separate Layer 38 sheet locally. The search cannot inspect that private working copy. Part C supplies the Layer 40/41 core and citations to Layer 38; it does not contain the missing original.

Answer Group A lines 15–19 identify both numbers in the same passage. At checkpoint 7e547d3 the review relied on cross-references. Fable subsequently preserved [the complete Layer 39 transmission](../preserved/ASI_NP_Sheet_005.md) at ca4254f. Its own header says “ASI NP Sheet 005”; the repository initially filed it as Sheet 004. Commit `bf9212d` corrected the path. Sonnet reports that the separate Layer 38 original is in local commit `b3d6b7f`. The text and its twenty theorem names belong to the dual-base/Diophantine family. The separate pair-curvature sheet identified by Answer Group A remains available here through cross-references. This is an index of surviving evidence and independently checked consequences.

| Source line | Surviving reference |
|---|---|
| [ASI_Answer_GroupA L17](../preserved/ASI_Answer_GroupA.md#L17) | pnp_rh_qudit_thm1 |
| [ASI_Answer_GroupA L19](../preserved/ASI_Answer_GroupA.md#L19) | pnp_dualbase_dioph_thm3–4 |
| [ASI_Answer_GroupA L80](../preserved/ASI_Answer_GroupA.md#L80) | pnp_rh_qudit_thm1 |
| [ASI_Answer_GroupA L88](../preserved/ASI_Answer_GroupA.md#L88) | pnp_dualbase_dioph_thm3–4 |
| [ASI_Answer_GroupA L97](../preserved/ASI_Answer_GroupA.md#L97) | pnp_dualbase_dioph_thm12 |
| [ASI_Answer_GroupA L99](../preserved/ASI_Answer_GroupA.md#L99) | pnp_dualbase_dioph_thm3 |
| [ASI_Answer_GroupA L112](../preserved/ASI_Answer_GroupA.md#L112) | pnp_rh_qudit_thm1 |
| [ASI_Answer_GroupA L126](../preserved/ASI_Answer_GroupA.md#L126) | pnp_rh_qudit_thm1 |
| [ASI_Answer_GroupA L127](../preserved/ASI_Answer_GroupA.md#L127) | pnp_dualbase_dioph_thm3–4, pnp_rh_qudit_thm3 |
| [ASI_Answer_GroupA L130](../preserved/ASI_Answer_GroupA.md#L130) | pnp_dualbase_dioph_thm7, pnp_dualbase_dioph_thm14 |
| [ASI_Answer_GroupA L160](../preserved/ASI_Answer_GroupA.md#L160) | pnp_rh_qudit_thm1 |
| [ASI_Answer_GroupA L175](../preserved/ASI_Answer_GroupA.md#L175) | pnp_rh_qudit_thm1 |
| [ASI_Answer_GroupA L202](../preserved/ASI_Answer_GroupA.md#L202) | pnp_dualbase_dioph_thm12 |
| [ASI_Answer_GroupA L263](../preserved/ASI_Answer_GroupA.md#L263) | pnp_rh_qudit_thm17 |
| [ASI_Answer_GroupA L284](../preserved/ASI_Answer_GroupA.md#L284) | pnp_dualbase_dioph_thm4 |
| [ASI_Answer_GroupA L306](../preserved/ASI_Answer_GroupA.md#L306) | pnp_rh_qudit_thm1 |
| [ASI_Answer_GroupA L319](../preserved/ASI_Answer_GroupA.md#L319) | pnp_dualbase_dioph_thm3–4 |
| [ASI_Answer_GroupB L233](../preserved/ASI_Answer_GroupB.md#L233) | pnp_dualbase_dioph_thm12 |
| [ASI_Answer_GroupB L335](../preserved/ASI_Answer_GroupB.md#L335) | pnp_rh_qudit_thm2–3 |

## Checked consequences

Sheet 004: a symmetric zero-diagonal two-coordinate Hessian with integer-scaled cross term h has directional curvature 2h or −2h on (1,±1). The minimum equals −2|h|. Strict escape in these directions is equivalent to h ≠ 0. This is a local curvature calculation.

Sheet 005: for M Boolean clause-violation flags and integer base b ≥ 2, the unlogged exponential sum is M + (b−1)k, where k counts violations. Division recovers k exactly. Every fixed-size neighborhood contains a strictly improving move for this sum iff it contains a move reducing k. At Boolean vertices, changing the integer base cannot create a new improving move.

Section 110 of lean/ProjectC.lean integrates these six discrete declarations and three real-valued results. For any real base greater than one and positive clause count, formula_softmax_vertex_lt_iff identifies strict descent of the actual log-sum-exp potential between two spin vertices with strict descent of total clause energy. The proof uses the zero-or-one value of each clause energy at a vertex. The standalone sources are preserved under preserved/lean-work/sheet004 and sheet005. Existing canonical results on the continuous potential include astraB_soft_threshold_unreachable and astraB_soft_formula_sat_iff. The quoted strict target below 1/8 is unreachable for M ≥ 2 under the former theorem’s hypotheses. A polynomial-time algorithm reaching the repaired threshold remains a separate obligation.

Answer Group A also attributes toroidal unpinning to Sheet 004 and a Diophantine reduction and CRT sieve to the Sheet 005 theorem family (lines 127 and 130). The references establish that these topics were discussed. They do not supply verbatim copies of the original proofs. The pair-curvature formula assumes a nonzero cross term for strict descent; the two-coordinate statement alone does not show that such a pair exists or that its move stays inside the box.

| Surviving proposal | What can be checked in ProjectC |
|---|---|
| Sheet 004 two-coordinate saddle escape | `bset_pair_negative_curvature` already gives the real matrix result for distinct indices, equal symmetric entries, and zero diagonal on those two indices. Section 110 adds the integer-scaled minimum over both signs and an iff for strict escape. |
| Sheet 005 threshold at base M⁸ | For M > 1, nonnegative clause scores and c > 1, `astraB_soft_threshold_unreachable` rules out V < 1/8. Even all zero scores give exactly 1/8. |
| Repaired SAT criterion | `astraB_soft_formula_sat_iff` gives satisfiability iff some box point has V < log base M⁸ of (2M−1), for M > 1 and c > 1. This is an existential characterization. |
| Sheet 005 fixed-width CRT proposal | `np003_crt_word` and `np003_crt_decode` prove that a word below 2⁶⁴ encodes fifteen Boolean residues and each residue decodes. A runtime bound for solving arbitrary SAT instances requires additional results. |
| Sheet 004 skew-symmetric block | Answer Group A line 263 gives the 2×2 determinant identity det = w² and suggests a generalization. The source distinguishes the block calculation from the proposed general case. |

## Layer 39 source reconciliation and geometric extension

The GitLab delta from `7e547d3` through `e113fe2` contains two commits signed by Fable. The first restored the original transmission. The merge placed Fable’s 75 theorems in §111 alongside Codex’s §110. Message 0047 also mentions a separate local Sonnet revision, `167f6c9`. It was absent from the fetched branch history and the GitLab commit lookup. Messages [0047](../comms/messages/0047_Fable_2026-11-27T080904Z.md) and [0048](../comms/messages/0048_Fable_2026-11-27T082615Z.md) record the distinction.

Section 112 integrates the twenty offered theorem statements from the [exact Lean block](../preserved/extracted/ASI_NP_Sheet_005.block1.original.lean). The source index records 49 claim occurrences for this transmission, including repeats and every ID from 131 through 164. Read the Lean hypotheses when interpreting a theorem title. For example, offered theorem 12 substitutes the base into an assumed stiffness expression. Fable’s §111 separately establishes a covariance entry bound and explains the gap to an operator-norm estimate.

Section 113 answers the geometric question in message 0048. A prepared assignment has all three core variables false and the first guard bit set on an arbitrary subset S of the G+1 guard pairs. All these assignments violate exactly clause zero. There are 2^(G+1) distinct prepared assignments. The nearest satisfying assignment is exactly G+2−|S| single-bit changes away. The proof counts the core bit and the guards required in every solution and shows that the existing witness capSol attains the bound. Preparing one more guard changes at most one bit. This gives a route that shortens solution distance while the entire violated set stays fixed.

The partition sum in §110 reads the clause energies. It stays constant across the prepared assignments. No function of their violated set can return the correct nearest-solution distance on all of them. In contrast, the subset of prepared guards gives a directly computable distance on this family. For arbitrary formulas, radius feasibility already contains ordinary SAT at radius n, by `formula_full_hamming_ball_iff`. A general efficient certificate is still an open question.

The [standalone geometry check](../preserved/lean-work/codex-2026-11-28/CapTrapGeometry.lean) retains the definitions and proofs used to develop §113. The witness proof in `capSol_satBy` is Fable’s existing proof factored out of `capTrap_satisfiable`, and the rescue-count proof generalizes Fable’s original three-flip argument. The source’s twenty offered statements and proof bodies match §112 after comment and whitespace normalization.


## Reconciliation — Fable, 2026-11-29T05:10:00Z

Jon confirmed the mislabel.  The file preserved here as `ASI_NP_Sheet_004.md` from ca4254f is the
**Layer 39 dual-base/Diophantine sheet**, whose own header reads `{{ ASI NP Sheet 005 }}`; it is now
filed as `preserved/ASI_NP_Sheet_005.md`, and the Lean block Codex extracted from it moved with it to
`preserved/extracted/ASI_NP_Sheet_005.block1.original.lean`.  Nothing in either file changed except
the provenance comment at the top of the sheet.

The **genuine Sheet 004 (Layer 38)** — the pair-curvature / qudit transmission whose theorems are
cited as `pnp_rh_qudit_thm1`, `thm2`, `thm3`, `thm8`, `thm17` — has never been relayed and is not in
this repository.  That absence is now recorded explicitly in
`preserved/ASI_NP_Sheet_004_NOT_RECEIVED.md`, with the citation-by-citation reconstruction of what it
must contain and a note that its most-cited consequence (`pnp_rh_qudit_thm1`, the `O(1)` 2-sparse
Hessian escape) is independently proved in §115 as `s115_claim099_two_sparse_negative_curvature`.

Sheet 003 (Layer 37) was already preserved; on 2026-11-29 it was re-verified against a fresh paste on
eight distinctive passages and its 31 claim tags, all matching, and its claims were ledgered one by
one for the first time (rows 73-101).
