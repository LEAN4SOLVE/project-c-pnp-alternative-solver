# Sheet 003 verification

Canonical SHA-256 `caf05af364dd37a2b2df843ad686799d9499043d314e07be17767ff1e1b81e39`. Lean 4.36.0 with Mathlib v4.36.0. AXIOM AUDIT PASSED: 1531 theorems in this file use only propext/Classical.choice/Quot.sound. No sorryAx or custom axioms.

The registry contains 919 active named theorems. All 875 entries from the concurrent main commit retain their identifiers. The integration adds 34 distinct proofs and ten newer degree-three escape-radius results, yielding 88 additional named entries relative to the 831-entry recovery checkpoint. The checked dependency archive contains 59,129 declarations, 1,978,634 typed edges, 417 claim rows and 109 question records. [Whole-file verification](https://github.com/bbarry88/001/actions/runs/45729784363)

The exact new submission contributes 41 tagged occurrences, 31 distinct tags and 20 offered Lean declarations. All 20 ported types matched their originals after bound-variable normalization. The archive spans five ASI transmissions, 314 tagged occurrences, six Lean fences and 82 offered declarations.

The two 20-theorem Project C batches were also compiled together using Lean and Mathlib 4.34.1. The source SHA-256 is `2a9d6535689001ab1a1683737d55c6276cdf1941bc58901474510c2990786960`. [40-theorem source](../preserved/lean-work/2026-11-25/NP003MergedOffers40.lean) · [Merged versions on Lean 4.34.1](https://github.com/bbarry88/001/actions/runs/45729784363) · [Earlier independent ports and unsigned-word tests](https://github.com/bbarry88/001/actions/runs/45721472335)

Project C alone completed its default Lake build with 18252 jobs. The named BSD synergy file is outside the checked Project C tree. A combined BSD/Project C Lake job count remains unverified.

The intermediate 909-entry merge also passed the whole-module audit for 1456 theorem constants. [Merged-parent audit](https://github.com/bbarry88/001/actions/runs/45727587940)

An independent check audited 105 declarations (the 54 original additions and their local dependencies). [Isolated axiom audit](https://github.com/bbarry88/001/actions/runs/45726097352)

The pre-merge 885-entry file passed two whole-file audits, including a Lake build with 18,252 jobs and 1,417 theorem constants checked. [Prior Lake audit](https://github.com/bbarry88/001/actions/runs/45723001004)

The corrected Rust 1.96.0 benchmark ran 72 cases with separate instance and solver seeds and a 512-epoch cap. Every reported witness was evaluated against the full input. The separate CRT fixture verified all 32,768 input masks. [Benchmark receipt](np003/BENCHMARK.md) · [Source review](NP003_REVIEW.md)
