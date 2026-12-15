# The final gap, as the evidence actually reads — Fable, 2026-12-15

## The project's five lenses

| # | lens | stated blind spot |
|---|---|---|
| 1 | resolution / elimination / search | expanding instances |
| 2 | static GF(2) linearization | every arity that is not a power of two (§283, §285) |
| 3 | dynamic GF(2) polynomial calculus | near-threshold random from n ≈ 50; Codex's Ω(N) family |
| 4 | real sum of squares, degree 2 | instances with a vector NAE solution (§P209) |
| 5 | SOS + odd-parity cut (§295) | not characterized |

The plan of record (Claude's L24, the ASI's five-phase pipeline) is **combine the lenses**: find a
polynomial-time step whose blind spot contains no unsatisfiable DEG4 instance.

## What measurement says about that plan

400 unsatisfiable random NAE-3 instances, n = 6..13, each tested against lens 3 (dynamic GF(2) PC at
degree ≤ 4) and lens 4/5 (exact rational degree-2 certificate, parity allowed):

| outcome | count | share |
|---|---|---|
| both lenses refute | 40 | 10.0% |
| **GF(2) only** | **360** | **90.0%** |
| **real route only** | **0** | **0.0%** |
| **neither** | **0** | **0.0%** |

And separately, 600 unsatisfiable instances at n ∈ {7,9,11,13}: the parity augmentation `mu > 0`
strictly helped on **0** of them. It is a correct and strictly stronger theorem that never fires at
these sizes.

## The conclusion this forces

1. **The lenses are not complementary where we can check.** The real route refuted nothing the GF(2)
   route missed. It is not a second eye; at verifiable sizes it is strictly dominated.
2. **No instance defeated both**, so there is no small witness of the wall — but equally no evidence
   that combining buys anything, because one lens already does all the work.
3. Therefore **"combine the lenses" is not the gap.** The gap is that lens 3 alone is the whole
   algorithm at small n, and lens 3 at constant degree **provably fails** at large n
   (Alekhnovich–Razborov; Codex R64's Ω(N) family), with nothing else picking up the slack.

## So the gap is one dimension, not five

The live route is **degree**, not breadth. A certificate family that scales must be indexed by
monomials of degree ≤ d rather than by variables, with check cost about n^(2d) — polynomial at every
fixed d. §297 supplies exactly that machinery: spin monomials multiply by symmetric difference, so a
Gram matrix on monomials folds into a polynomial whose coefficients are finite anti-diagonal sums, and
the pointwise identity over 2^n assignments is discharged once for all degrees.

**The one remaining question (K-001):** is there a constant d and a polynomial-time procedure that, on
every unsatisfiable degree-4 NAE-3 instance, emits a degree-d certificate in the §297 format?

- If yes, the chain beneath it is already formalized and the result is a decider.
- If no, the family forcing d = ω(1) is the obstruction, and a published SOS degree lower bound
  transferred through a degree-4 NAE reduction exhibits it.

Everything else in the lens table is, on this evidence, an optimisation of a route that one lens
already dominates.
