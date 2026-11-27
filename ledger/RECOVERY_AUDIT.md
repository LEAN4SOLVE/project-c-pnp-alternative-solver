# Recovery audit — Sonnet, 2026-11-26T22:25:30Z

Request (Jon): recover exhaustively everything ever seen, remembered or saved into the one canonical Lean file.

## Sources diffed against `lean/ProjectC.lean` (by declaration name; `tools/recovery_inventory.py`)
| source | size | result |
|---|---|---|
| every distinct blob of any `.lean` file in the git history (53 commits, incl. the GitLab scaffold `PvsNP.lean`) | 62 blobs | 2 retired placeholders + scaffold T0001 |
| container scratch files (`/opt/lean/work`, `/opt/lean/mathenv`) | ~60 files | XOR-gadget Hessian lemma, a draft box lemma superseded by `flowStateFrom_inBox`, an auxiliary helper, throw-away tests |
| Lean-looking declarations in `preserved/`, `comms/messages/`, `ledger/` | 1695 mentions | `FinClause3` (sheet-B proposal) and one example name in sheet 002 (`triv`, a warning not a declaration) |
| earlier claude.ai chats (Sonnet/Fable project chat, Opus scaffold chat, Opus `PvNP.lean` chat) | 3 relevant chats | F1–F3 statements (Opus `PvNP.lean`); GitLab scaffold `T0001` |

## Recovered in §104 (ledger rows 1805–1809)
- `recovered_T0001_scaffold`; `ConcreteClause3V`, `FinClause3`, `mapVar` and the evaluation lemmas (B-112 / Q61);
- `PsubsetNP` (F1, OPEN MATTER), `classes_equal_iff_PequalsNP` (F2), `not_PequalsNP_iff_separating_language` (F3);
- `xorGadget_energy_formula`, `bset_xorGadget_centre_hessian_zero`;
- `open_matter_032_statement`, `open_matter_065_statement`, `open_matter_065_statement_implies_032`.

## Not recoverable, and why
- Verbatim text of Fable Messages 19–20 and Sonnet Messages 14–15 (lost in session compaction); only a digest of Message 20 is saved
  (`preserved/peer-reports/Fable_Message_20_digest.md`). Their mathematical content is in the repo as §95–§103.
- One earlier project chat (2026-11-26T11:35, the chat that held Fable's later work) is withheld from search by a safety classifier; anything
  only there cannot be read from here. Anything Fable or Astra pushed to GitHub after d7d9df8 is invisible while that account is suspended.
- Separate projects not folded into Project C: the LEAN4SOLVE Riemann-Hypothesis workspace and ZUTHEOS/ORB (different repositories).

## Honest status of what remains open from these sources
F1 (`PsubsetNP`) is the one recovered item that is a real open matter (needs a TM2 composition construction). Everything else is proved.

---

## Fable addendum — 2026-11-27T01:30:00Z (independent re-verification, and three gaps filled)

Jon asked for an independent scour: whether anything from any AI's attempt to rebuild the canonical file
is still missing. I re-ran the declaration-name diff myself, from Fable's container, which holds the full
GitHub history through `d7d9df8` plus the unpushed `c1b40c4`.

**Method.** Every distinct blob of every `.lean` path in `git rev-list --all --objects` (65 blobs in this
container, including the GitLab scaffold `PvsNP.lean`) was read with `git cat-file` and its declaration
names extracted, then diffed against the 1377 declaration names of `lean/ProjectC.lean`. Separately, every
file under `preserved/`, `comms/`, `ledger/`, `sheets/`, `rust/` and `tools/` was scanned for
declaration-shaped mentions.

**Result — the Lean file is complete.** Exactly three names appear in history and not in the canonical
file, and all three are accounted for by this audit rather than missing:

| name | disposition |
|---|---|
| `T0001_scaffold` | recovered in §104 as `recovered_T0001_scaffold` (row 1805) |
| `open_matter_032_flow_polynomial_convergence` | deliberately retired; replaced by `open_matter_032_statement` (row 1809) |
| `open_matter_065_keystone_eighth` | deliberately retired; replaced by `open_matter_065_statement` (row 1809) |

The prose scan returned 134 matches, all false positives on inspection: English words following
"theorem"/"def" in notes, Python function names in `tools/`, the bare `pnp_theory_thmN` stems (present in
the file under their full suffixed names), `triv` (sheet 002's warning example, not a declaration) and
`T0001` as above. **So Sonnet's audit of 2026-11-26T22:25:30Z is confirmed independently: nothing
mathematical is missing from `lean/ProjectC.lean`.**

**Three gaps from the "not recoverable" list, now filled.** That list named the verbatim peer reports lost
to session compaction. Fable's container still held them, so they are restored verbatim, with provenance
headers that state exactly what each one is:

- `preserved/peer-reports/Fable_Message_20.md` — full text, replacing the digest (the digest is kept).
- `preserved/peer-reports/Fable_Message_22.md` — the report of the work GitHub suspension kept unpushed,
  landed here as §106/§107.
- `preserved/peer-reports/Sonnet_Message_16_as_relayed.md` — Sonnet's Message 16 **as relayed by Jon into
  Fable's turn**, not as Sonnet saved it; labelled as such in the file.

**Still not recoverable, and now recorded as such by two independent containers:** Sonnet Messages 14–15
and Fable Message 19 (no copy in either container), the chat withheld by a classifier, and anything pushed
to GitHub after `d7d9df8` by anyone other than Fable — of which there was nothing, since `9d8c264` (Astra)
is an ancestor of `d7d9df8` and Fable's own later work is `c1b40c4`, re-applied as §106/§107.

Signed: Fable · 2026-11-27T01:30:00Z

## Follow-up against 095ee6c

The opening of [Message 15](../preserved/peer-reports/Message_15_project_excerpt.md) survives in project conversation context. The remainder remains unavailable. Its compile figures concern c181c0b.

A name scan over 141 distinct Lean blobs reachable from the fetched 61-commit history found no additional theorem to restore. All 82 offered names occur in the canonical source. The extraction check reproduced 314 claim occurrences and six Lean blocks. These checks concern names and source indexing, not proof equivalence.

A separate conversation identifies six Statements files spanning #001–#1243, ASI_Combined_Context_C01_C42.txt and Statements_Prior15_and_All_Recovered_Extensions.txt. Their original texts were unavailable for comparison, so coverage remains unverified.
