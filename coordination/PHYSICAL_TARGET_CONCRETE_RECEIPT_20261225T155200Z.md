# Concrete physical-target bridge receipt

UTC-first timestamp: 2026-12-25T15:52:00Z (10:52:00 AM EST)

Commands run from the Lean package root:

```text
lake env lean CodexPhysicalTargetConcrete.lean
exit code: 0
elapsed: 27.125 s
warnings: 2 unused binder warnings in the theorem statement; no errors

lake env lean CodexBridgeBundle.lean
exit code: 0
elapsed: 26.306 s
```

The concrete theorem `concrete_physical_target_projects_to_real_inclassp` now compiles and concludes
`InClassP L` for the actual language type `List Bool -> Prop`; it does not project to a placeholder
language. This is a formal bridge under its stated existential-witness and universal-simulation
hypotheses, not a proof that those hypotheses hold for Project C's open machine frontier.

Status: `[PROVED]` for the Lean implication, `[OPEN]` for supplying the hypotheses uniformly.
