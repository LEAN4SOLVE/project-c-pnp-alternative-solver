# Fable's build environment and the module-chain verification recipe

Recorded 2026-11-27 so the receipts in `ledger/MANIFEST.md` can be reproduced by anyone.

## Toolchain
```
leanprover/lean4:v4.36.0
```
Mathlib pinned at: fc4f59e5
Container: 2 vCPU, 8 GB RAM, plus 7.5 GB of swap added by hand (`/swapfile` 6 G, `/swapfile2` 1.2 G,
`/swapfile3` 200 M).  Swap is NOT persistent across container recycles — it must be re-enabled with
`swapon` at the start of a session, or every compile of this file is OOM-killed.

## Why the file is verified in modules
A single `lake env lean lean/ProjectC.lean` is OOM-killed (exit 137) above roughly 17 000 lines even with
`LEAN_NUM_THREADS=1`.  The file is therefore split at the `/-! # §10  The ledger` header and again at
`-- BEGIN GENERATED REGISTRY`, and each piece is compiled separately.  Every declaration is covered by
exactly one piece, and the pieces import each other in order, so the chain is a genuine check of the whole
file rather than of its parts in isolation.

```bash
L=$(grep -n "/-! # §10  The ledger" lean/ProjectC.lean | cut -d: -f1)
head -$((L-1)) lean/ProjectC.lean > Base.lean                 # §0 .. last Fable/Sonnet/Astra section
(echo "import Base"; echo; tail -n +$L lean/ProjectC.lean) > Tail.lean
R=$(grep -n "BEGIN GENERATED REGISTRY" Tail.lean | cut -d: -f1)
A=$(grep -n "^#audit_axioms" Tail.lean | head -1 | cut -d: -f1)
{ head -$((R-1)) Tail.lean; echo; sed -n "$(grep -n '# §11' Tail.lean | cut -d: -f1),${A}p" Tail.lean; } > TailA.lean
(echo "import TailA"; echo; tail -n +$R Tail.lean) > TailB.lean
{ cat Base.lean; echo; sed -n '/^open Lean Elab Command in/,/^#audit_axioms$/p' lean/ProjectC.lean; } > BaseAudit.lean

export LEAN_NUM_THREADS=1
lake env lean -o .lake/build/lib/lean/Base.olean  -i .lake/build/lib/lean/Base.ilean  Base.lean   # ~20 min
lake env lean -o .lake/build/lib/lean/TailA.olean -i .lake/build/lib/lean/TailA.ilean TailA.lean  # ~8 min
lake env lean TailB.lean                                                                          # ~3 min
lake env lean BaseAudit.lean   # the prefix again, with §11 appended, to audit its theorems  ~20 min
```

`#audit_axioms` walks `env.constants.map₂`, i.e. the CURRENT module only, so each piece audits its own
theorems and the prefix must be re-run with the audit appended (the `BaseAudit` step).  Between steps,
`sync; echo 3 > /proc/sys/vm/drop_caches` keeps the page cache from competing with Lean for the cgroup's
memory; without it the later steps are the ones that get killed.

Signed: Fable · 2026-11-27
