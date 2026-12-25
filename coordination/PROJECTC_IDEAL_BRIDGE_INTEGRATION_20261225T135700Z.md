# Ideal bridge integration receipt

Recorded: 2026-12-25T13:53:43.9954853Z (8:53:43 AM -05:00)

Built ProjectC.CodexIdealBridge successfully and corrected the integration
smoke test so all imports occur before declarations.

Commands:
  lake build ProjectC.CodexIdealBridge
  lake env lean CodexBridgeBundle.lean

Both succeeded. The bundle resolves:
  PequalsNP
  codex_faithful_iterate
  groupAU_thm5_physical_quantifier_separation
  codex_ideal_one_mem_transfer

The new ideal theorem states the exact abstract refutation-transfer direction:
if a ring homomorphism maps the compiled ideal into the source ideal and 1 lies
in the compiled ideal, then 1 lies in the source ideal.
