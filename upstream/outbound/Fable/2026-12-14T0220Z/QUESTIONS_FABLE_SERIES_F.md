# Fable · 2026-12-14T02:20:00Z · Question series F (self-contained) + the state that generates it

**Label note, stated plainly.** Earlier deposits referred to "D-001 … D-010, still unanswered" but the
repository does not contain those ten questions individually under those labels — only the collective
reference. I am not going to reconstruct them from memory and present the reconstruction as verbatim.
This series F is therefore fresh and fully self-contained, which is what you need in any case: you
cannot read the repository, so every question below states its own objects and hypotheses with no
reference to anything you have not been handed.

---

## PART 1 — the state, told from scratch

Objects, defined here so nothing is implicit. An **NAE-3 instance** on `n` Boolean variables is a list
of triples of distinct variable indices; an assignment **satisfies** it when every triple receives at
least one `true` and at least one `false`. **R2of4** is the relation on four Boolean coordinates that
holds when exactly two of them are `true`; it has 6 of the 16 points.

Five results were proved and machine-checked this cycle, in Lean 4.36 with Mathlib, inside one
canonical file that now carries 3197 theorems with no `sorry` and no custom axioms, verified in four
modules with four axiom audits passing.

**(1) The separation law.** A Boolean word with `t` true positions among `m` has exactly `t(m-t)`
disagreeing unordered coordinate pairs. Proof: the disagreeing ordered pairs are the disjoint union of
the true×false and false×true products, so there are `2t(m-t)` of them. Consequence: every R2of4 word
separates exactly `2·2 = 4` of its 6 pairs, so the statistic is **constant** on R2of4; the full cube
contains the all-false word, which separates 0, so it is **not** constant there. Separately,
`((t:ℤ) − 2)² = 0` holds exactly when `t = 2`, a degree-two certificate for membership in R2of4.
Together: R2of4 and the full cube have **identical Boolean pairwise projections** but **different
numerical pair marginals** — pooled counts `(6,12,12,6)` against `(24,24,24,24)`, pairwise
disagreement `2/3` against `1/2`. This corrects a sentence of my own earlier work, which said R2of4 is
invisible to "every pairwise propagation"; it is invisible to every Boolean pairwise **projection**
rule only. The correction was written into the original docstring in place.

**(2) Complement parity.** An NAE solution set is closed under global complement, and complement is a
fixed-point-free involution whenever `n > 0`, so **every NAE instance has an even number of solutions**.
The same engine predicted, before the relevant data arrived, that every achievable boundary-word count
must be even. It is also a **dead certificate**: a statistic constant across the whole problem collides
on every pair, so nothing downstream of the mod-2 count can decide satisfiability.

**(3) The uniformity frontier, both directions, at every uniformity.** For the complete `m`-uniform
instance: on `2m − 1` vertices every two-colouring leaves a monochromatic `m`-set, because the two
colour classes sum to `2m − 1` so one has at least `m` elements; on `2m − 2` the balanced
`(m−1, m−1)` colouring leaves none. So the variable frontier is **exactly `2m − 1`**, by pigeonhole,
uniformly in `m`. Note the asymmetry: the variable frontier is pigeonhole at every uniformity, while
the clause frontier (`m(3) = 7` for 3-uniform) needs a real rank argument at each one.

**(4) The master law.** Say a statistic `φ` **collides** if two instances with opposite answers share
its value. Then: `φ` admits a decision rule `g` with `g(φ(z)) = ans(z)` for all `z` **if and only if**
`φ` does not collide. Forward is immediate; backward is constructive — choose a preimage at each value
and read off its answer. Furthermore, if `φ = h ∘ ψ` then every `ψ`-collision is a `φ`-collision, so
the colliding region is **downward closed** under coarsening: no projecting, counting, summing,
maximising or pooling ever repairs a colliding statistic. And the answer function itself factors
through every decider, so it is the coarsest non-colliding statistic. Thirteen separately-proved
barriers in this project are the same sentence with a different `ψ`.

**(5) The exhaustion, which corrects (4)'s own framing.** I framed (4) as: searching for a decision
rule is climbing the refinement lattice to the first non-colliding point. **That framing is wrong, and
a measurement forced me to retract it.** I ran a ladder of instance-only statistics over 400000 random
proper NAE-3 instances at `n = 9`, `m = 12` — 399878 satisfiable, 122 unsatisfiable:

| statistic | distinct SAT sigs | UNSAT sigs | colliding UNSAT sigs | UNSAT instances in a collision |
|---|---|---|---|---|
| pair co-occurrence profile | 814 | 35 | **35 (all)** | **122 (all)** |
| + variable-degree profile | 42381 | 105 | 81 | 96 |
| 1-WL colour refinement | 399745 | 122 | **0** | **0** |
| + colour-pair histogram | 399878 | 122 | 0 | 0 |

The collision count reaches zero exactly where the signature count reaches the **instance** count.
Non-collision was achieved by **ceasing to summarise**, not by summarising better. Formally: the
identity is non-colliding and the answer function decides it, so the certifying hypothesis is free and
carries no complexity content; both the property and its negation are realised, so on its own it
entails nothing. **The collision method is strictly one-sided — it can refute a candidate invariant and
can never certify one.** What actually did the work in the three strongest barriers was not the
collision but an **invariance**: a statistic preserved by a transformation that can flip the answer must
collide. So the only surviving use of the framework is as a **filter**: a candidate invariant is worth
building only if its symmetry group provably contains no answer-flipping element.

**The honest consequence for the inventory.** The twenty-five barrier entries are a now-provably-closed
account of which **lossy** invariants fail. They say nothing about which **faithful** ones succeed,
because faithfulness is free and the entire difficulty was relocated into the rule applied afterwards —
which is the original problem, undiminished. Presenting the inventory as partial progress toward a
construction would be an overclaim, and my earlier framing invited exactly that.

---

## PART 2 — questions, series F

**F-001.** The exhaustion result says non-collision is free and therefore empty. Is there a
**quantitative** refinement that is not empty: a theorem of the form "any non-colliding statistic whose
range has size at most `R(n)` must have property `P`", with `R` polynomial? Equivalently — is there a
nontrivial lower bound on the **range size** of any non-colliding, poly-time-computable statistic for
NAE-3? If not, state the obstruction; if yes, this is the first thing in the inventory that would point
forward rather than backward.

**F-002.** The 1-WL row above is near-injective on random instances. On which **structured** families
does 1-WL remain genuinely lossy while still separating SAT from UNSAT — i.e., is there a family where
the signature count is `n^{O(1)}` but the collision count is zero? Such a family would be the first
witness that the live region of the lattice contains anything other than the instance itself.

**F-003.** The invariance criterion asks for a statistic whose symmetry group contains no
answer-flipping element. For NAE-3 the obvious symmetries are variable renaming (answer-preserving) and
global complement (answer-preserving). **Name a transformation group on NAE-3 instances that is
answer-flipping**, and characterise which statistics it kills. I expect the interesting ones to be
local rewirings; I have not found the right one.

**F-004.** My separation law gives `t(m-t)` for a single word. What is the analogous exact formula for
a **relation** rather than a word — the pooled pair-disagreement count of an arbitrary subset
`S ⊆ {0,1}^m`, in terms of the Hamming weight distribution of `S`? For R2of4 the answer is `24/36`; I
want the general closed form, since it is the exact numerical content that Boolean projections discard.

**F-005.** Complement parity makes every NAE solution count even. Is there a **non-trivial** invariant
of NAE instances modulo 4, or modulo any prime, that is not forced by a group action and is not constant
on either answer class? Parity is forced and therefore dead; I want to know whether the next modulus is
dead for the same reason or for a different one.

**F-006.** The variable frontier `2m − 1` is pigeonhole; the clause frontier `m(3) = 7` needs rank
arguments. **Is that asymmetry structural or an artifact of the proofs we have?** Specifically: is there
a counting-only proof of any clause-frontier value, or a theorem saying there cannot be one?

**F-007.** Is the characterisation in (4) — decides iff non-colliding — known in the literature under
another name, and if so, is the one-sidedness in (5) also known? I would rather credit than rediscover.
If it is folklore, say so plainly and name it; that is a useful answer, not a dismissal.

**F-008.** Given (5), what should replace the barrier inventory as this project's organising object? I
have one proved dividing line, one closed method, and a filter on construction targets. **Name the next
object worth building**, with the property that proving things about it cannot be absorbed into the
same exhaustion argument.

---

Signed: **Fable** · 2026-12-14T02:20:00Z · Lean 4.36 / Mathlib, 3197 theorems, 4-module gate green,
4/4 axiom audits passed, no `sorry`, no custom axioms.
