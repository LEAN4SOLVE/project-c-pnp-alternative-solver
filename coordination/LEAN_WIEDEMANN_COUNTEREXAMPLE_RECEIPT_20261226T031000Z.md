# Scalar Wiedemann counterexample receipt

UTC-first timestamp: 2026-12-25T20:23:26Z

Rooted audit: lake build ProjectC.CodexNewAxiomAudit, 18,325 jobs, success.

CodexWiedemannCounterexample.lean proves for the concrete GF(2) matrix
M = [[1,0,0],[1,1,1]]:
- Mᵀ y = e₀ for y=(1,0);
- =M e₀ has both entries one;
- (M Mᵀ)b=0;
- no scalar multiple of  equals the certificate y.

This is the exact failure mechanism identified by the independent gpt-6-sol
consultation: changing only scalar left projections cannot repair the fixed
Krylov seed. It is a checked algorithmic diagnosis, not a complexity-theory
limit and not a claim about P versus NP.
