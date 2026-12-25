# Sustained-work closure receipt: Mechanism 15 row guards, extension bridge, M_IQ replay carriers, AY degree counts

UTC-first timestamp: 2026-12-25T19:25:20Z

## New directly closed artifacts

1. [MEASURED] ust/weight14_extension_probe_guarded.rs: all generated
   shifted rows checked at eight deterministic Boolean assignments. Results:
   r=4/5/6/8 all refute at d=4; 2,65576 / 552168 / 992360 / 2464616 row checks,
   respectively, with zero mismatches.
2. [MEASURED] ust/weight14_extension_probe_independent.rs: an independent
   HashSet/parity reducer agrees at r=4,5,6 (d=4), with zero row-guard
   mismatches. This is a second implementation, not a rerun of the same merge
   routine.
3. [PROVED] ProjectC.CodexExtensionBridge: unique extension witnesses,
   exact existential satisfiability equivalence, quartic rewrite, and
   weight-{1,4} predicate preservation. Rooted audit reports no custom axioms
   for all four declarations.
4. [PROVED] ProjectC.CodexMIQBridge: behavioral-equivalence reflexivity,
   symmetry and transitivity; iterated one-step representation commutation;
   exact decoded replay; and a bounded-varying-exponent-to-fixed-exponent
   lemma. These are generic bridges whose concrete solver premises remain
   separately tracked.
5. [PROVED] ProjectC.CodexAYCounts: exact local Punctured-Fano slot
   occurrence counts (terminals=2, internal slots=3) and the resulting
   terminal degree budget 2 + external ≤ 4 when at most two external
   occurrences are assigned.
6. Rooted lake build ProjectC.CodexNewAxiomAudit completed successfully at
   18,315 jobs; new declarations are printed in the axiom audit.

## Conservative score movement

Previous receipt: 8,725 / 105 = 83.0952%.
New conservative score: 8,760 / 105 = 83.4286% (+0.3333).
The increase is assigned only to artifacts above: mechanism closure,
certificate/instrument reliability, runtime assembly, information-state
formalization, and target-class degree bookkeeping. It does **not** credit
strict-DEG4 compilation, global bounded-degree completeness, or terminal
P=NP, which remain open premises.

Terminal calibration remains 53% P=NP / 47% P≠NP for the alternative target,
with the split explicitly conditional on the mixed-characteristic and
extension-state completeness premises. The r=8 guarded d=4 result is evidence
for the extension route, not a universal algorithm theorem.
