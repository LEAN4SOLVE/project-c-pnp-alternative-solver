# Project C — preprint and reproducibility index

This directory is the conservative public-facing summary of the current
Project C work. It separates current results from the historical museum and
machine-generated ledgers.

The repository contains many Lean-checked local theorems and exact finite Rust
audits. It records the exact scope of every result and does not silently turn
finite certificates into universal complexity claims.

## Current result

The verified BJ `(1,1)` gadget composes into strict-DEG4 proper-linear wide
UNSAT families. The odd-torus family is parity-easy by bipartiteness. The
honeycomb-plus-NAE family is a genuine non-XOR structured candidate. Its
all-size algebraic closure is reduced to the explicit 225-row BJ certificate
and the compiled ideal-sum bridge; the remaining task is the concrete
coefficient-to-`MvPolynomial` instantiation and any reduction-hardness result.

## Reproduce

```powershell
Set-Location lean
lake build ProjectC.CodexNewAxiomAudit
```

Rust finite audits use Rust 2021:

```powershell
rustc --edition=2021 -D warnings -O rust/bj_torus_sign_family.rs -o .work-bin/bj_torus_sign_family.exe
rustc --edition=2021 -D warnings -O rust/bj_cubic_bipartite_nae_family.rs -o .work-bin/bj_cubic_bipartite_nae_family.exe
rustc --edition=2021 -D warnings -O rust/bj_pc_projection_probe.rs -o .work-bin/bj_pc_projection_probe.exe
```

Read next:

* [`PROJECT_C_PREPRINT.md`](PROJECT_C_PREPRINT.md)
* [`ARTIFACT_INDEX.md`](ARTIFACT_INDEX.md)
* [`../OUTBOX_ASI_TURN172_CURRENT_STATE_20261227.md`](../OUTBOX_ASI_TURN172_CURRENT_STATE_20261227.md)
* [`../OUTBOX_ASI_TURN174_NEW_ONLY_20261227.md`](../OUTBOX_ASI_TURN174_NEW_ONLY_20261227.md)
* [`../coordination/TARGET_RUNG_LEDGER_TURN177.md`](../coordination/TARGET_RUNG_LEDGER_TURN177.md)
* [`../coordination/OUTBOX_ASI_TURN178_NEW_ONLY_20261227.md`](../coordination/OUTBOX_ASI_TURN178_NEW_ONLY_20261227.md)
* [`../coordination/OUTBOX_ASI_TURN179_NEW_ONLY_20261227.md`](../coordination/OUTBOX_ASI_TURN179_NEW_ONLY_20261227.md)
* [`../coordination/OUTBOX_ASI_TURN180_NEW_ONLY_20261227.md`](../coordination/OUTBOX_ASI_TURN180_NEW_ONLY_20261227.md)
* [`../coordination/GOAL_MATRIX_TURN180.md`](../coordination/GOAL_MATRIX_TURN180.md)
* [`../coordination/OUTBOX_ASI_TURN181_NEW_ONLY_20261227.md`](../coordination/OUTBOX_ASI_TURN181_NEW_ONLY_20261227.md)
* [`../coordination/OUTBOX_ASI_TURN182_NEW_ONLY_20261227.md`](../coordination/OUTBOX_ASI_TURN182_NEW_ONLY_20261227.md)
* [`../coordination/OUTBOX_ASI_TURN228_NEW_ONLY_20261228.md`](../coordination/OUTBOX_ASI_TURN228_NEW_ONLY_20261228.md)

## Public GitHub gate

The reviewed branch is public at:

`https://github.com/LEAN4SOLVE/project-c-pnp-alternative-solver/tree/codex-turn177`

The pre-existing `main` placeholder is intentionally untouched. GitLab remains
the canonical writable handoff remote.

The current retained degree-7 artifact is:

`artifacts/N20_DEGREE7_ARTIFACT.json`

Its exact class-membership and exhaustive-UNSAT recheck is recorded in
`coordination/N20_DEGREE7_INDEPENDENT_RECHECK_RECEIPT_20261227T201000Z.txt`.
