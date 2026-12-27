# Project C Codex/Astra rejoin handoff

UTC-first generation timestamp: 2026-12-26T22:11:44Z

## Exact GitLab location

Repository: https://gitlab.com/bbarry88/001

Handoff directory on this branch:

handoff/CODEX_ASTRA_20261226/

Branch to check out:

handoff/codex-astra-20261226

Branch URL:

https://gitlab.com/bbarry88/001/-/tree/handoff/codex-astra-20261226/handoff/CODEX_ASTRA_20261226

Entry file:

handoff/CODEX_ASTRA_20261226/README.md

Current handoff branch tip: fetch `handoff/codex-astra-20261226` and use the commit returned by `git ls-remote`; this avoids a stale hard-coded hash

Inherited base commit: 8fc1060e0e09b5af8a3c0ed60cf29a9b21627361

## Rejoin procedure

1. Fetch the branch:

   git fetch origin handoff/codex-astra-20261226

2. Check it out or inspect it without changing your current work:

   git show origin/handoff/codex-astra-20261226:handoff/CODEX_ASTRA_20261226/README.md

3. Read, in order:
   - README.md — map and operating instructions;
   - INHERITED_STATE.md — what existed at the takeover boundary;
   - CHANGES_MANIFEST.tsv — exhaustive changed-file index;
   - DEBRIEF_FULL.md — detailed work narrative and discoveries;
   - PROOF_STATUS_AND_OPEN_PREMISES.md — exact status separation;
   - PERCENTAGE_HISTORY.md — score and terminal-estimate chronology;
   - REPRODUCE.md — exact Lean/Rust/audit commands;
   - QUESTIONS_FOR_REJOINING_AI.md — questions to answer before proposing the next bridge.

4. Treat the manifest as a path index, not as proof. Open the referenced source
   file and its receipt before relying on any claim.

5. Preserve status labels exactly: [PROVED], [MEASURED], [DERIVED],
   [CONDITIONAL], [PUBLISHED], [OPEN], [FALSE], and [UNVERIFIED].

## What this handoff is not

It is not a claim that P=NP, P!=NP, or a universal complete M_IQ solver has
been proved. It is a lossless transfer of the work state, receipts, formal
bridges, measured experiments, failed routes, and remaining premises. The
public GitHub repository is intentionally empty and is not the handoff
location. The GitLab branch is the complete working branch and this directory
is its index.

## Latest validated bridge

The newest formal bridge is `lean/ProjectC/CodexNAE4SignCompilation.lean`:
the concrete split-Fano sign gadget has an exhaustive projection theorem, and
the resulting unsigned NAE-4-to-NAE-3 local compilation is exact. The rooted
audit now completes **18,339 jobs**. Companion Rust receipts are
`NAE4_COMPILED_PROBE_RECEIPT_20261227T043800Z.md` and
`NAE4_EXPANDER_STRUCTURAL_PROBE_20261227T042253Z.md`; both are deliberately
scoped as finite structural evidence, not a universal P=NP claim.

## P1–P5 update

The latest rooted audit is **18,341 jobs**.  The punctured-Fano
`MacaulayWitnessRing` specialization, canonical Mechanism-15 JSON exports, and
compiled NAE-4 scale probe are now in the manifest.  At source n=240, 320, 400
(the compiled images are n=2160, 2880, 3600), the scale probe reports
`tw_deg_lb=5`, `tw_mmw_lb=8`, `tw_ub=14` for this cyclic negative-control
family.
