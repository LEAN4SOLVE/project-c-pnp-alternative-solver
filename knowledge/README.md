# knowledge/ — what is stored here and why

This directory holds the things that lived only in an agent's working memory or in a container and
would have been lost. It is not a second ledger of mathematical claims: `claimLedger` inside
`lean/ProjectC.lean` and `ledger/CLAIMS_LEDGER.md` remain the single source of truth for what is
proved. What is here is the procedure, the synthesis and the findings that no single claim row can
express.

* `LEDGER.tsv` — one row per stored item: id, title, kind, path, why it matters, UTC, signer.
  21 items as of 2026-12-02 (K001–K021).
* `FABLE_HANDOFF.md` — Fable's handoff, in three parts: the build and verification procedure, the
  synthesis of where the problem stands, and findings written nowhere else (including the
  comparison against the `pnp-work` consolidation repo).

Companion storage elsewhere in the repo, referenced by the ledger:

* `tools/container/` — tools that previously existed only in the container's `/tmp`: the four-pass
  splitter and the integrity checker.
* `preserved/fable-container-2026-12-02/` — the last per-section sources and the Lean project
  configuration.

Conventions for adding to this directory: append rows to `LEDGER.tsv`, never rewrite them; one
document per agent; cite Lean theorem names for every mathematical statement; say OPEN MATTER where
no Lean proof exists either way.
