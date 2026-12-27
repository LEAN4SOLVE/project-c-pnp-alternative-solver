# Lean NAE-4 / split-Fano closure receipt

**UTC-first timestamp:** `2026-12-27T04:30:00Z` (2026-12-26T23:30:00-05:00).  
**Command:** `lake build ProjectC.CodexNewAxiomAudit` from `lean/`  
**Result:** `Build completed successfully (18339 jobs)` on the final rerun; full
output is in `LEAN_FINAL_NAE4_STRUCTURAL_AUDIT_20261227T044500Z.txt`.

The new module `lean/ProjectC/CodexNAE4SignCompilation.lean` is imported by
`CodexNewAxiomAudit.lean`.  The following theorems compiled and were included
in the rooted audit:

* `ProjectC.fanoSplit_projection`: the seven-clause, eight-variable split-Fano
  relation projects exactly to `y ≠ z`, by finite Boolean case reduction;
* `ProjectC.fanoSplitClauses_proper`, `ProjectC.fanoSplitClauses_linear`, and
  `ProjectC.fanoSplitClauses_occurrence_le_three`: the concrete clause list is
  proper, pair-linear, and has occurrence at most three;
* `ProjectC.fanoSplitClauses_nodup_and_count` and
  `ProjectC.nae4_fano_split_clause_and_auxiliary_counts`: exact no-duplicate
  and `7`/`9`/`8` count checks.
* `ProjectC.nae4_complement_closed`: NAE-4 is complement-closed;
* `ProjectC.nae4_signed_auxiliary`: the semantic two-clause signed NAE-4
  decomposition;
* `ProjectC.nae4_unsigned_fano_split_compilation`: replacing the sign with the
  split-Fano gadget gives an **unsigned** NAE-3 witness exactly iff NAE-4 holds;
* `ProjectC.nae4_fano_split_blowup`: the abstract `n = n₀ + 8k`, `m = 9k`
  accounting obeys `3m ≤ 4n`.

The new theorem axiom lines are:

```text
ProjectC.fanoSplit_projection depends on [propext, Quot.sound]
ProjectC.nae4_complement_closed depends on [propext]
ProjectC.nae4_signed_auxiliary depends on [propext, Quot.sound]
ProjectC.nae4_unsigned_fano_split_compilation depends on [propext, Quot.sound]
ProjectC.nae4_fano_split_blowup depends on [propext, Quot.sound]
```

No `sorryAx` and no project-defined custom axiom appeared.  The result is a
semantic finite-gadget theorem; it does **not** yet prove that arbitrary many
copies preserve global pair-linearity or connectedness.  Those incidence
conditions remain separate obligations.
