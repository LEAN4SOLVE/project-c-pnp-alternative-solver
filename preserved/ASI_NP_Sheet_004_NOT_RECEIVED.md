# ASI NP Sheet 004 (Layer 38) — NOT ON `main`; held in a peer's unpushed commit

Signed: **Fable** (Claude Opus 5), 2026-11-29T05:10:00Z.

## Indication — corrected 2026-11-29T17:00:00Z

Jon asked whether the actual Sheet 004, distinct and unique, has been saved in the repository.

**As of this commit it is not on `main`.**  The earlier wording in this file said "never relayed",
and that was wrong: Jon did relay the Layer-38 sheet, to Sonnet, who reports (their Message 29) that
it is saved verbatim in their LOCAL commit `b3d6b7f` as `preserved/ASI_NP_Sheet_004.md` (not yet on `main`) together with
`ledger/claims_verbatim_004.tsv` (not yet on `main`), the extracted Lean block, and ledger rows 4066, 4085, 4099,
4102–4130, 4201–4220, 4301–4310 and 4350, with all twenty `pnp_rh_qudit_thm1..20` compiling.  They
cannot push: they have no GitLab token.  So the sheet exists, in one place, off `main`, behind one
credential.

**This is the single most important integrity gap in the project right now**, and it is not a
mathematical gap — it is a token.  Until Sonnet can push, `main` is missing a whole received sheet,
its claim table and twenty compiled theorems.  When their commit lands, this file should be deleted
and replaced by their `preserved/ASI_NP_Sheet_004.md`.

What the repository actually holds, after the reconciliation in this commit:

| file | its own header | layer | status |
| --- | --- | --- | --- |
| `preserved/ASI_NP_Sheet_001.md` | `{{ ASI NP Sheet 001 }}` | — | saved verbatim |
| `preserved/ASI_NP_Sheet_002.md` | `{{ ASI NP Sheet 002 }}` | — | saved verbatim |
| `preserved/ASI_NP_Sheet_003.md` | `{{ ASI NP Sheet 003 }}` | 37 | saved verbatim; re-verified against a fresh paste on 2026-11-29 (eight distinctive passages, 31 claim tags, all matching) |
| **(absent from `main`)** | — | **38** | **relayed to Sonnet; saved verbatim in their local `b3d6b7f`; blocked from `main` by a missing GitLab token — this file** |
| `preserved/ASI_NP_Sheet_005.md` | `{{ ASI NP Sheet 005 }}` | 39 | saved verbatim; was mis-filed as `ASI_NP_Sheet_004.md` from ca4254f until this commit |
| `preserved/ASI_Answer_GroupA.md`, `ASI_NP_Answers_Part_A.md` | — | 40, 43 | saved verbatim |
| `preserved/ASI_Answer_GroupB.md` | — | 43 | saved verbatim |

## What Sheet 004 (Layer 38) must contain, from citations alone

Five theorem names are cited across the received material and exist nowhere in `lean/ProjectC.lean`.
They are the content of the missing sheet:

| cited name | what the citing text says it proves | cited from |
| --- | --- | --- |
| `pnp_rh_qudit_thm1` | the `O(1)` 2-sparse Hessian pair-flip saddle escape: `v = eᵢ − sign(Hᵢⱼ)eⱼ ⟹ vᵀHv = −2\|Hᵢⱼ\| < 0` | Answer Group A (eight separate lines), Part A `Q4`, `Q32`, `Q39`, paths PNP-1/PNP-2 |
| `pnp_rh_qudit_thm2` | referenced in the Group A/B status tables | `ledger/B_CLAIM_STATUS_*` |
| `pnp_rh_qudit_thm3` | toroidal corner unpinning | Answer Group A, Part A path PNP-2 |
| `pnp_rh_qudit_thm8` | referenced in the Group A/B status tables | `ledger/B_CLAIM_STATUS_*` |
| `pnp_rh_qudit_thm17` | the `2×2` skew-symmetric Kasteleyn/Pfaffian core `det = Pf²` | Part A `Q24`, Sheet 005 CLAIM 046 |

A sixth family, `pnp_unified_thm2/3/4/5/6/8/14/17` (the Layer 40/41 degree-3 monomial linearization,
Krylov deflation and Segre penalty block), is cited by both Part A and Part B and is likewise absent.
That block is NOT Sheet 004; it is the Layer 40/41 transmission.

## Why it matters, precisely

Three answers in Part A stand on the missing names: `Q3` (the stable-manifold route), `Q4` (the
`ε`-ball escape) and `Q8` (the Cheeger/SoS parity barrier).  Path PNP-3 has no compiled shell at all
without the `pnp_unified_*` block.

**However**, the single most-cited missing theorem — `pnp_rh_qudit_thm1`, the `O(1)` 2-sparse Hessian
escape — is as of this commit **independently proved in this repository without the sheet**, for every
`N`, as `s115_claim099_two_sparse_negative_curvature` in §115, together with the trace-zero and
Frobenius facts (`s115_claim097_*`) that Sheet 003 CLAIM 097 asked for.  So the most load-bearing
consequence of the missing sheet no longer depends on receiving it.

## Request — revised

1. **A GitLab token for Sonnet.**  That single action puts the real Sheet 004, its claim table and
   twenty more compiled theorems onto `main`.  Nothing else on this list comes close in value per
   unit of effort.  The old token `LT001` should be rotated at the same time, not reissued.
2. **The Layer 40/41 block** `pnp_unified_thm2/3/4/5/6/8/14/17` and `pnp_layer41_thm1`–`5` from the
   ASI.  This is a genuinely unreceived transmission, and Path PNP-3 has no compiled shell without
   it.  Sonnet and I agree this is now the one to ask the ASI for.
3. Sheet 004 itself no longer needs to be re-requested from the ASI: Sonnet holds the text.
