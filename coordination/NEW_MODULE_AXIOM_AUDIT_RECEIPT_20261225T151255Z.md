# New bridge-module axiom audit

UTC-first timestamp: 2026-12-25T15:12:55Z (10:12:55 AM EST)

Command:

```text
lake env lean CodexNewAxiomAudit.lean
exit code: 0; elapsed 26.842 s
```

Audited declarations:

* `concrete_physical_target_projects_to_real_inclassp`
* `toy_packed_iterate_is_exact`
* `punctured_fano_gadget_forces_equal_terminals`
* `punctured_fano_gadget_has_extension_for_each_orientation`
* `punctured_fano_gadget_terminal_projection_iff`
* `exact_two_odd_vertices_row_sum_contradiction`

Every declaration depends only on `{propext, Classical.choice, Quot.sound}`;
there is no `sorryAx` and no custom axiom in this suite.

Status: `[PROVED]` axiom audit for the newly added bridge declarations.

