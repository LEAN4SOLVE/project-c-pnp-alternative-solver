# Museum review: ASI Groups Y, Z, and AA

UTC-first timestamp: 2026-12-25T15:47:23Z (10:47:23 AM EST)

## Artifacts read

The three full museum artifacts were read from the local `pnp-work` corpus:

* `sources/S0083__ASI_GroupY.md` — Group Y;
* `sources/S0084__ASI_GroupZ.md` — Group Z;
* `sources/S0090__ASI_GroupAA.md` — Group AA.

Their claims are historical source material, not automatic authority over the
active `001` checkout. I extracted the useful local algebra and separately
recorded every global leap that still needs a carrier.

## Independently promoted and kernel-checked

`lean/CodexMuseumYZAA.lean` now proves:

1. the exact GF(2) quadratic representation of a three-variable NAE clause;
2. the violation factorization into two affine equalities;
3. all three affine syzygies annihilating the violated-clause indicator;
4. the integer spin-square identity `(Σ s_i)^2 = 1 + 8*viol`; and
5. the general observable factor theorem
   `exists g, g ∘ φ = ans` iff `ans` is constant on every fiber of `φ`.

The module builds as `ProjectC.CodexMuseumYZAA`, the canonical bridge bundle
builds with it, and the standard axiom audit reports no custom axioms or
`sorryAx` for the four local algebraic theorems. The spin theorem uses only
`propext`; the observable theorem uses the standard choice/propext/quotient
axioms already permitted by the project.

## Claims retained with corrected status

### Group Y

* `[PROVED]` The NAE indicator is degree-two over GF(2). This is local truth
  table algebra and is now independently recompiled.
* `[PROVED]` A costed-statistic fiber theorem can rule out answer-flipping
  symmetries when a decision rule actually factors through the statistic.
* `[CONDITIONAL]` Cost-conservation inequalities are useful only after a real
  complexity lower bound and a fully specified statistic cost are supplied.
* `[OPEN]` The local degree-two NAE identity does **not** by itself yield a
  global degree-two Macaulay refuter or an O(n^6) solver for every formula.
  The missing step is global completeness/row-span transfer.

### Group Z

* `[PROVED]` The affine factorization and syzygies are valid local identities.
* `[PROVED]` The spin-square mod-eight invariant is valid pointwise.
* `[DERIVED]` Feedback-vertex branching can reduce a stated `2^s` branch count
  to `2^f` when the dependency-graph hypotheses and a complete post-branch
  solver are actually supplied.
* `[OPEN]` The museum text does not provide the complete dependency graph
  construction, post-branch semantics, or a proof that every residual clause
  is solved by the claimed topological rule.
* `[OPEN]` The HalvingScheme/ETH claims remain conditional and are not active
  Project C terminal proofs.

### Group AA

* `[PROVED]` The internal-shift collapse is already represented by the active
  ideal bridge and the new local syzygies reinforce it.
* `[DERIVED]` A five-phase decider architecture is a coherent decomposition:
  peeling, block analysis, bounded-degree elimination, dynamic saturation, and
  a residual solver.
* `[OPEN]` `DECIDER_V1` is not a complete decider until each phase has a formal
  transition invariant, termination measure, semantics-preservation theorem,
  and a uniform cost bound. In particular, “dynamic degree 3 succeeds” and
  “strong blocks additively decompose” are not credited from the museum prose.

## New cross-connection

The useful bridge is now explicit: Z's affine syzygies explain why the local
row generator can remove certain internal shifts without increasing degree;
the row-invariant module connects that algebra to the Rust rows; and the ideal
bridge supplies the correct quotient-level interpretation. What remains is the
global invariant showing that repeated local syzygies preserve completeness
and terminate with a uniformly polynomial basis. That is the exact missing
bridge, not an unspecified “hard input” assumption.

## New questions logged for external review

1. Can the affine syzygies be lifted to a formally specified dynamic-PC
   transition that preserves the row-span decision invariant?
2. What precise hypothesis makes feedback-vertex branching complete rather than
   merely a search-tree reduction?
3. Can the Group-AA five phases be stated as one Lean transition system with a
   decreasing potential and a single soundness/completeness theorem?
4. Does any claimed degree-three dynamic result include the high-girth,
   non-block-factored family, or only copied/local gadgets?
5. Which late museum declarations are genuinely in a compilable source archive,
   and which exist only as handoff prose?

Status: local algebra `[PROVED]`; global solver and terminal theorem `[OPEN]`.
