# Verified dual certificate soundness receipt

UTC-first timestamp: 2026-12-25T20:35:11Z

Rooted build: 18,329 jobs, success.

CodexVerifiedCertificate.lean proves that for any finite ZMod 2 matrix,
if every row vanishes on an assignment and a dual vector satisfies
Mᵀ y = e₀ while the constant coordinate evaluates to one, then False.
This is the exact kernel bridge from a verified Rust residual check to an UNSAT
certificate. It deliberately does not claim certificate discovery,
Macaulay-row provenance, or universal solver completeness.
