# Project C — preprint and reproducibility index

This directory is the conservative public-facing summary of the current
Project C work. It separates current results from the historical museum and
machine-generated ledgers.

The repository contains many Lean-checked local theorems and exact finite Rust
audits. It does **not** contain a proof of P=NP or P!=NP.

## Current result

The verified BJ `(1,1)` gadget composes into strict-DEG4 proper-linear wide
UNSAT families. The odd-torus family is parity-easy by bipartiteness. The
honeycomb-plus-NAE family is a genuine non-XOR structured candidate, but its
global PC degree and reduction hardness remain open.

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

## Public GitHub gate

The candidate URL `https://github.com/bbarry88/001` currently returns
**Repository not found**. No public GitHub push has been attempted. The
GitLab-verified tree is ready to mirror once Jay supplies the exact public
GitHub repository URL or creates it.
