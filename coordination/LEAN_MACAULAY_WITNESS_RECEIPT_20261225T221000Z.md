# Macaulay witness transfer receipt

UTC-first timestamp: 2026-12-25T19:37:03Z

Rooted command: lake build ProjectC.CodexNewAxiomAudit
Result: success, 18,319 jobs.

ProjectC.CodexMacaulayWitness proves:
- MacaulayWitness is an explicit finite-list bounded-degree carrier;
- map_macaulay_witness_degree_nonincrease transports a witness through a
  ring homomorphism when generator images and multiplier degree nonincrease
  are supplied;
- macaulay_witness_zero supplies the empty witness.

The proof is deliberately conditional on the stated hgen and hdeg
premises; it does not promote generic ideal membership to bounded-degree
membership. This closes the reusable degree-filtered transfer carrier and
keeps the full global generator-instantiation target explicit.
