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
