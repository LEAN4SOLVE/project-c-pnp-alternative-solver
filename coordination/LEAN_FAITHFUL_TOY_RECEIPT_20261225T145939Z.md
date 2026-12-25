# Packed faithful-emulation toy receipt

UTC-first timestamp: 2026-12-25T14:59:39Z (9:59:39 AM EST)

Artifact: `lean/CodexFaithfulToy.lean` and canonical package copy
`lean/ProjectC/CodexFaithfulToy.lean`.

Commands:

```text
lake env lean CodexFaithfulToy.lean
exit code: 0; elapsed 27.788 s

lake build ProjectC.CodexFaithfulToy
exit code: 0; build completed successfully (18,255 jobs; target 25 s)

lake env lean CodexBridgeBundle.lean
exit code: 0; elapsed 27.882 s
```

The theorem `toy_rep_unrep` checks all eight packed states, and
`toy_packed_iterate_is_exact` proves exact iteration for every natural number of
steps. This is a finite-state, lossless emulation certificate for the supplied
toy quotient only; it does not establish a complete polynomial symbolic state
representation for NP-complete inputs.

Status: `[PROVED]` for the finite-state commuting bridge; `[OPEN]` for the
general completeness/basis-size premise.

