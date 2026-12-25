# Lean receipt: CodexIdealBridge

Recorded: 2026-12-25T13:51:52.9800050Z (8:51:52 AM -05:00)
Command: lake env lean CodexIdealBridge.lean
Exit code: 0
Elapsed: approximately 30 seconds including Mathlib elaboration.

The theorem codex_ideal_one_mem_transfer proves the generic substitution
bridge: if  : S ->+* R maps the compiled ideal J into the source ideal I,
and 1 ∈ J, then 1 ∈ I. This is the exact ideal-membership direction needed
for a concrete polynomial-calculus refutation-transfer theorem. It does not
supply the concrete substitution or assert a refutation exists.
