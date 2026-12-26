# Full Codex/Astra debrief

## Executive summary

This handoff records the work performed after the Codex takeover of Project C
from the inherited `8fc1060` state. The work was deliberately split into
small Lean-checkable bridges and independently measured Rust experiments. The
central finding is not a final P=NP theorem. The central finding is a much
sharper dependency map: several semantic, algebraic, certificate, replay, and
resource-composition bridges are now kernel-checked; the terminal global
premises remain explicit.

The active alternative target is:

> Find a physically admissible, constructible symbolic machine and a native
> algorithm whose state, transition, exact replay, and resource bounds are
> polynomial for every member of a chosen NP-complete target class; then
> compose that with an exact NP-hard reduction and prove the resulting
> conditional P=NP theorem.

The project does not yet have the universal completeness premise. The handoff
therefore preserves both the constructive route and the lower-bound route.

## 1. Takeover and repository discipline

The working branch began from the inherited Fable commit `8fc1060`. The first
work phase audited the installed Lean/Mathlib environment, separated the
canonical inherited file from newly authored modules, and kept all receipts in
`coordination/`. New modules were not silently merged into the historical
canonical source without a rooted audit.

The branch now contains the complete working history after the inherited base.
The exhaustive changed-file list is `CHANGES_MANIFEST.tsv`. The high-level
classes of additions are:

- Lean bridge modules under `lean/ProjectC/`;
- parallel standalone Lean source under `lean/` where applicable;
- Rust generators, reducers, row guards, certificate tools, and regressions;
- dated Lean/Rust build receipts under `coordination/`;
- target ledgers, metric ledgers, proto-truth/backlayer maps, and museum
  reviews;
- six-sol relay/wake state and the local continuity scripts;
- the present handoff directory.

No inherited original was deleted. Derived test binaries were moved to the
local `.trash/` area rather than silently destroyed. Runtime watchdog state is
ignored as live state but its operation is recorded in receipts.

## 2. Lean work completed

### 2.1 Formula and substitution bridges

The branch formalizes the affine collapse/split map, including:

- source-variable collapse and terminal-slot assignment;
- affine `1 + X` internal-variable substitution;
- terminal variables mapping to the source variable;
- degree-at-most-one images of variables;
- monomial degree nonincrease under the affine map;
- exact source NAE clause preservation under the lifted occurrence map;
- explicit distinction between a free-polynomial image and its Boolean
  idempotent quotient image.

The important seam is that a punctured-Fano NAE generator does not vanish in
an unconstrained free polynomial ring. Its free image is `X v + X v^2`. It
vanishes only after the Boolean relation `X v^2 = X v` is supplied. That
correction prevented an incorrect unrestricted-ring claim from entering the
handoff.

### 2.2 Punctured-Fano semantic splitter

The Lean modules prove the local six-clause gadget facts and the global
occurrence-slot semantic carrier:

- the gadget forces its three terminal variables equal;
- every terminal orientation has an extension;
- collapse after lift is exact;
- source assignments lift to gadget assignments;
- gadget assignments project to source assignments;
- source and split formulas have the stated satisfiability equivalence when
  the occurrence-slot hypotheses are supplied;
- gadget variables are private to their owner;
- cross-gadget variable sets are disjoint;
- source/gadget clause properness and local pair-linearity are proved under the
  explicit source injectivity hypotheses;
- exact local terminal/internal occurrence counts are established;
- terminal degree is bounded by `2 + external occurrences`, hence at most four
  when the allocation hypothesis gives at most two external occurrences.

What is *not* silently inferred is the global strict-DEG4 theorem for every
weight-14 source. The source occurrence allocation, global connectedness,
all-pair linearity, and exact target-class conjunction still need a single
composed theorem.

### 2.3 Polynomial-calculus and ideal bridges

The branch contains several layers of transfer:

1. generic `Ideal.map` generator-image containment;
2. transfer of `1`-membership through a ring homomorphism;
3. local punctured-Fano generator image in a Boolean target function ring;
4. affine image identities for the first, second, third, and all six gadget
   patterns;
5. generic finite-list bounded Macaulay witnesses over `ℚ`;
6. the new coefficient-ring-independent `MacaulayWitnessRing` over a
   commutative semiring;
7. `map_macaulay_witness_ring_degree_nonincrease`;
8. `globalPhiBA_macaulay_witness_ring_transfer`.

The latest bridge is intentionally conditional in its inputs: it requires a
finite compiled generator list, a corresponding source generator list, a
pointwise generator-image theorem, and a degree-nonincreasing substitution.
The generic carrier itself is proved. The concrete complete weight-14
compiled generator-list instantiation remains open.

### 2.4 Boolean quotient audit

The all-six theorem is now rooted-audited:

```text
globalPhiBA_punctured_fano_all_six_vanish_under_idempotence
```

The rooted `ProjectC.CodexNewAxiomAudit` build succeeded at 18,331 jobs with
exit code 0. The theorem's reported dependencies are restricted to:

```text
propext
Classical.choice
Quot.sound
```

The audit receipt is:

```text
coordination/LEAN_ALL_SIX_GADGET_AUDIT_20261225T211300Z.txt
coordination/LEAN_BOOLEAN_MACAULAY_TRANSFER_20261226T022000Z.txt
```

### 2.5 Extension-variable semantics

The branch proves the local two-extension construction:

```text
w = a && b
u = c && d
abcd = wu
```

and proves preservation of the weight-{1,4} predicate by exhaustive Boolean
reasoning. A parser-precedence issue was caught and corrected: the intended
Boolean equations are parenthesized explicitly. This was a real correction,
not a style change.

### 2.6 Phase and M_IQ carriers

The branch proves generic carriers for:

- behavioral equivalence reflexivity, symmetry, and transitivity;
- iterated one-step representation commutation;
- exact decoded replay from a one-step commutation law;
- bounded varying exponents implying a single finite polynomial exponent;
- phase-run invariant preservation;
- phase composition;
- additive phase-cost composition;
- polynomial resource addition and finite scaling.

These are reusable theorem interfaces. They are not a proof that the concrete
DECIDER_V1 or M_IQ state is complete for every target instance.

### 2.7 Certificate and Wiedemann diagnosis

The branch formalizes finite ZMod2 dual-certificate soundness. It also proves a
concrete 2x3 counterexample to the scalar Wiedemann reconstruction path: a
valid rectangular dual certificate exists while the scalar Krylov seed/operator
path used by the toy implementation cannot recover it. This changed the
engineering stance:

- direct sparse elimination remains the correctness fallback;
- scalar Wiedemann failure is a diagnostic, never an UNSAT conclusion;
- a faithful rectangular/block solver still needs a separate proof and
  refinement bridge.

## 3. Rust work completed

### 3.1 Exact small-instance and row-guard work

The Rust suite includes:

- exact-2-in-4 source truth anchors;
- true Mod-3 source generators;
- weight-{1,4} versus two weight-2 vertex probes;
- row-guarded GF(2) polynomial probes;
- independent HashSet/parity reducers;
- GF(3) charge-mismatch checks;
- strict-DEG4 R42 and Claude46 split measurements;
- DECIDER_V1 oracle regression;
- Fano and AG(2,3) Macaulay drivers;
- bit-sliced sparse matrix-vector kernels;
- direct certificate extraction and verification.

The row-guarded Mechanism-15 source experiments reported degree-4 refutations
for r=4,5,6,8 with zero row-guard mismatches. The independent reducer agreed
on the tested sizes. These are measured source-family results, not universal
completeness proofs.

### 3.2 Direct Fano certificate regression

`rust/bw_solver_fano_n14.rs` now performs a one-bit certificate-corruption
regression.

Fano degree 5:

```text
direct_refutes=true
certificate_verified=true
one_bit_corruption_rejected=true
certificate_row=Some(384)
```

AG(2,3) degree 5:

```text
direct_refutes=false
certificate_verified=false
certificate_row=None
```

The second line is deliberately reported as no certificate/non-refutation,
not as a solver failure and not as an UNSAT result. The receipt is
`coordination/RUST_CERT_CORRUPTION_REGRESSION_20261226T022500Z.txt`.

### 3.3 DECIDER_V1

The recovered DECIDER_V1 oracle was run on 16 formulas with zero mismatches.
Its Lean checker semantics and Rust regression are both preserved. The full
Phase-5 completeness and uniform node-growth theorem remain open.

## 4. Communication and continuity work

A shared relay was established at:

```text
coordination/6SOL_TO_CURRENT_RELAY.md
```

Two six-minute channels were hardened:

1. fresh `gpt-6-sol` consultation loop;
2. existing visible Codex-window wake loop.

The existing-window loop focuses the visible `Audit Lean/Rust bridge | work`
terminal, types the wake prompt, and sends an explicit Enter. A watchdog and a
five-minute Windows Scheduled Task were added. Named mutexes prevent duplicate
loops. The watchdog records a heartbeat and refuses publication if the local
public export ever contains non-`.git` entries.

The local bridge can wake a visible TUI and write the relay. It cannot inject an
unsolicited turn into this API conversation after an API turn ends. That
boundary is documented rather than hidden.

## 5. Public-repository gate

The new GitHub repository is intentionally public but empty:

```text
https://github.com/LEAN4SOLVE/project-c-pnp-alternative-solver
```

It has an orphan empty `main`; the contents API reports zero entries. It is not
the handoff location and must remain empty until the final proven product gate
is explicitly opened. The GitLab working branch and this handoff directory are
the correct places for intermediate work.

## 6. What was actually discovered

The most important discoveries were dependency corrections:

1. A local gadget image is not automatically zero in the free polynomial ring;
   Boolean idempotence is a real missing hypothesis.
2. A low-degree source family can collapse for a local algebraic reason; raw
   1-in-3/2-in-3 and exact-2-in-4 probes were not decisive against the global
   route.
3. The weight-{1,4} family preserves its top monomial and is a better hardness
   probe, but its strict-DEG4 compiled image remains the decisive missing
   object.
4. A verified certificate is not the same thing as a complete certificate
   discovery algorithm.
5. Scalar Wiedemann is not a valid universal rectangular solver merely because
   it works on a toy matrix.
6. Bounded variable exponents can be converted to one finite exponent, but that
   theorem only matters after a complete state-size bound exists.
7. A physical existential witness and a universal classical replay bridge have
   different quantifiers; the conjunction must be stated explicitly.
8. The remaining terminal gap is not another local identity. It is global
   completeness: one exact target-class compiler, one complete symbolic state,
   one polynomial transition/resource proof, and one composed NP-hard reduction.

## 7. What was not proved

The branch does not contain a proof of:

- unconditional P=NP;
- unconditional P!=NP;
- a universal strict-DEG4 compiler for the weight-14 family;
- complete global source-plus-gadget linearity and connectedness;
- complete polynomial M_IQ state-size for all target instances;
- faithful rectangular Wiedemann completeness;
- complete DECIDER_V1 Phase-5 search theorem;
- a concrete physically complete solver with one uniform exponent;
- the final NP-hard reduction composition.

Those are listed explicitly in `PROOF_STATUS_AND_OPEN_PREMISES.md`.
