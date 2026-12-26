# Proof status and open premises

## Status key

- `[PROVED]`: direct Lean theorem or rooted build/audit receipt exists.
- `[MEASURED]`: reproducible Rust or exhaustive computation receipt exists.
- `[DERIVED]`: follows from named proved facts but is not itself the final rooted
  theorem requested.
- `[CONDITIONAL]`: theorem is proved under explicitly named premises.
- `[PUBLISHED]`: external literature result, not formalized here.
- `[OPEN]`: required bridge has not been proved in this repository.
- `[FALSE]`: only used when a counterstatement is itself proved or a measured
  claim has a direct counterexample; do not confuse with “not yet proved”.

## Proved or rooted

- Rooted `ProjectC.CodexNewAxiomAudit`: 18,331 jobs, exit code 0.
- Standard-axiom reports for the new modules: only `propext`,
  `Classical.choice`, and `Quot.sound` where applicable.
- Global occurrence-slot splitter satisfiability carrier.
- Punctured-Fano local terminal equality and extension semantics.
- Source-to-split and split-to-source assignment directions under explicit
  hypotheses.
- Local gadget properness and pair linearity.
- Cross-gadget variable disjointness.
- Local occurrence counts and terminal degree budget.
- Global compiled-clause properness under source injectivity.
- Affine source-clause polynomial preservation.
- Free gadget image identity `X + X^2`.
- All-six gadget image vanishing under explicit Boolean idempotence.
- Generic ideal-map containment and `1`-membership transfer.
- Generic coefficient-ring bounded Macaulay witness transfer.
- Extension-variable uniqueness, quartic rewrite, and weight-{1,4} predicate
  preservation.
- Behavioral equivalence laws, replay carriers, and bounded-exponent lemma.
- Phase invariants, composition, and additive resource carriers.
- ZMod2 dual-certificate soundness.
- Scalar Wiedemann 2x3 obstruction.
- DECIDER checker semantics.
- Physical quantifier separation and generic resource-composition carriers.

## Measured

- Row-guarded weight-14 two-extension probes: d=4 for r=4,5,6,8 on the
  tested source family, with zero row-guard mismatches.
- Independent HashSet/parity reducer agreement on tested sizes.
- GF(3) charge checks on the tested weight-14 source family.
- Strict-DEG4 split measurements for R42 and Claude46 benchmark constructions.
- DECIDER_V1 oracle: 16 formulas, zero mismatches.
- Fano degree-5 direct sparse certificate, verified.
- Fano one-bit corruption rejection, verified.
- AG(2,3) degree-5 no-certificate/non-refutation result.
- 64-lane sparse matvec core self-tests.

## Conditional

- An actual finite complete M_IQ state plus polynomial transitions, exact replay,
  and an exact NP-hard reduction would imply the alternative P=NP target.
- Generic bounded-degree transfer becomes a concrete PC lower-bound transfer only
  after the full source-plus-gadget generator list and all image hypotheses are
  instantiated.
- A finite exponent theorem applies only after a uniform state-size/transition
  bound is actually proved.

## Open terminal premises

1. Exact strict-DEG4 compilation of the weight-14 source into NAE.
2. Global proof of source-plus-gadget properness, pairwise linearity,
   connectedness, and degree-four membership as one theorem.
3. Concrete full-generator Boolean-quotient degree-d transfer.
4. Faithful rectangular/block Wiedemann solver or a complete exact sparse
   fallback with Rust-to-Lean refinement.
5. DECIDER_V1 Phase-5 completeness and uniform node/resource bounds.
6. Complete M_IQ behavioral quotient for every target instance.
7. Polynomial state-size and transition-cost completeness.
8. Actual `rep`, `bitStep`, and `absStep` commutation theorem.
9. Physical admissibility/replay instantiation for the actual solver.
10. Complete NP-hard reduction composition.
11. Final conditional theorem with all premises instantiated.

No local receipt closes these terminal premises by implication alone.
