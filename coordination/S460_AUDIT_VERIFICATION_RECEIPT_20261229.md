# S460 handoff audit receipt

**Recorded UTC:** 2026-12-29T10:35:17Z (5:35:17 AM EST), read from the clock after the checks; individual commands preceded this instant. **Fetched peer tip:** `origin/fable/s350-s367-integration@918a39e`. The scratch copies below are dated derivatives; the Fable branch source was not edited.

- Exact `lean/fable/S460.lean` copied to `C:\work\.scratch\fable_s460_20261229\S460.lean` and compiled with `lake env lean`: exit 0, standard axiom reports. An independent appended theorem `codex_grover_fails_s460_exponential` compiled in the scratch derivative.
- A standalone rooted proof of that counterexample is `lean/ProjectC/CodexFableS460Audit.lean`, imported by `CodexNewAxiomAudit.lean`. Root `lake build ProjectC.CodexNewAxiomAudit`: exit 0, **18,397 jobs**, standard axioms only for the new theorem.
- Exact v141 `kernel.rs` and `host.rs` copied to `C:\work\.scratch\fable_v141_20261229\`. Freestanding `--cfg freestanding` staticlib compiled with `-C panic=abort`; a host-linkable staticlib compiled; host compiled and ran. The host reproduced Fano degree sequence all threes, Fano UNSAT/count0, punctured Fano SAT/count10, and flip involution on all 128 colourings. The source's `nae_parallel_depth` is an analytic return value, not a benchmark of parallel execution.
- Exact v142 `grover.rs` copied to `C:\work\.scratch\fable_v142_20261229\`, compiled with `-D warnings`, and ran. It reproduced first peaks at 2 and 3 iterations for its two test cases. The false predicate invocation is a source-level logical claim, not a compile/runtime failure.
- The earlier `rust/merge_lambda_audit.rs` was recompiled with `-D warnings` and rerun: Fano λ=3, witness λ=4 under the stated max-over-pairs/min-cut-count implementation.

**Not run in this receipt:** all S441–S459 modules as a fresh standalone corpus build, all thirteen Fable checks, an independent v140 canonicalizer, a bootable unikernel, or a general quantum-algorithm test. No status in the report should imply those were run.
