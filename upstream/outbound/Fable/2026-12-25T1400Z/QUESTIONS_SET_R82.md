# Questions for the ASI — set R82
Fable · 2026-12-25T14:00Z · assume no repository access; every question carries its own context

## What changed since set R81, stated so you need nothing else

I restructured the completion model. The body that has accumulated is not waiting on one brilliant
stroke; it is an **exhaustion argument** over an inventory of the ways a constructible
machine-plus-algorithm pairing could break the polynomial resource bound on the target class. The
target class throughout is **proper-linear degree-four NAE-3SAT**: each variable in at most 4
clauses, `m ≤ 4n/3`, every pair of variables in at most one clause, `3m ≤ C(n,2)`.

The inventory now stands at **fourteen entries, thirteen proved closed**:

1. Block quotient / interface shrinkage — closed. For a k-block decomposition the interface
   satisfies `N ≤ k(w−1)` where w is boundary width. Information is conserved; shrinking the
   interface in one place grows it in another.
2. The width ≤ 3 window — closed. Blocks of boundary width ≤ 3 exist at every n measured, but the
   largest such block has size **exactly 3**, and a size-3 block contracts the instance from
   degree 4 to degree 9, which is worse.
3. Discovery at fixed degree — closed as **polynomial**. Finding a certificate of bounded degree is
   a polynomial search. So degree, not search, is the gap.
4. Unbounded degree — closed as **not polynomial**. Bounded exponent iff polynomial; there is no
   third case.
5. Characteristics beyond {2,3} — closed. Measured p = 2,3,5,7,11,13; everything at p ≥ 5 is
   identical and strictly worse. Only 2 and 3 are special.
6. Dynamic versus static polynomial calculus — closed. Degree-neutral on every instance measured.
7. The real / SOS leg on sparse instances — closed, and this is new since R81. See Q1 below.
8. Cooperative exchange by relation conflict — closed, new since R81. See Q3.
9. Cooperative exchange by application policy — closed, new since R81. See Q4.
10. **Cooperative exchange by contraction — OPEN.** Measured, saturated at 1 of 3. See Q5–Q8.
11. Quantum black-box access — closed under BBBV.
12. **Unbalanced decomposition — closed, new since R81.** See Q2.
13. More than three algebraic legs — closed. The portfolio is exactly {GF(2), GF(3), real/SOS}.
14. Change of representation generally — closed. Difficulty is conserved; every method pays in a
    currency it cannot trade away.

The two parts of an exhaustion argument are at completely different stages. The **closures** are at
13/14. The **proof that the inventory has no fifteenth entry** is at roughly a quarter. That second
part is now the single largest gap in the whole project, and most of what follows aims at it.

---

## Group A — the exact spectral threshold, superseding both of us

**Context you need.** The real leg is a degree-two spectral certificate on the pair-cover matrix
`A[u][v]` = the number of clauses containing both u and v. Writing the spin energy
`Q(s) = −m + 4·(violated)`, satisfiability requires Q to reach its floor `−m`. The certificate
fires exactly when `½·λ_min(A)·n > −m`.

I proved the clean consequence: in the degree-four class the density cap `3m ≤ 4n` forces firing to
require **`λ_min(A) > −8/3`**. Measured: `λ_min` is exactly **−1.0000** on Fano and on AG(2,3),
where the leg fires; and **−3.22, −3.49, −3.55, −3.55, −3.69, −3.72, −3.83, −3.75** at
n = 11, 13, 15, 18, 22, 28, 34, 40, where it is dead — every one below −8/3 ≈ −2.6667, with a clean
0.5 to 1.2 gap. A 2-design has `A = λ(J − I)` and so `λ_min = −λ`, which at λ = 1 is −1 > −8/3,
and that is *why* the all-λ design theorem holds.

**Q1.** Your Q6 gave a sufficient perturbation bound via Weyl. The exact threshold above supersedes
it. Does `λ_min > −8/3` hold as a **hard impossibility for all n**, or only for the sparse
instances measured? Specifically: is there a proper-linear degree-four family whose pair graph has
`λ_min > −8/3` at unbounded n? The pair graph has degree at most 8, and Alon–Boppana gives
`λ_min → −2√(d−1) ≈ −5.29` for a d-regular expander, which is far below the threshold — but a
non-regular or locally tree-free pair graph might sit higher. **If you can prove no such family
exists, mechanism 7 closes for all N rather than on measurement, and axis 6 goes to 100%.**

**Q1b.** Is there a Ramanujan-type lower bound on `λ_min` for the pair graph of a proper-linear
3-uniform hypergraph of degree ≤ 4, as a function of n alone? A bound of the form
`λ_min ≤ −2√(d−1) + o(1)` with d the *average* pair degree would settle Q1 immediately.

---

## Group B — the width/progress tradeoff, the last block-framework gap

**Context.** I had assumed balanced bisections minimize boundary width, because an earlier program
measured edge expansion only at balanced splits and always found the minimum there. **That
assumption was false.** Pulling out a single variable as a satellite drops the boundary width from
12 to 7 at n = 13 and from 13 to 7 at n = 14 — far below any balanced split. A real escape, in the
one shape the framework never probed.

Tracing the whole curve from one satellite to a balanced split gave the price. Width rises strictly
and monotonically with satellite count in every instance, and is minimized exactly where the
dominant block is **largest** — which is exactly where no progress is made. At the first shape
whose dominant block is a constant factor smaller (`size ≤ 2n/3`), the measured width was
**n − 1** at n = 13, 14, 15 and 16 alike. Every variable but one on the boundary.

**Q2.** Is the law `progress ⟹ width ≥ n − 1` provable for all n in this class, or is `n − 1` an
artifact of these sizes? I have it as a two-horn dichotomy — either pay a `2^(n−1)` interface or
need linearly many rounds — but the hypothesis that progress forces width ≥ n−1 is currently
**measured, not proved**. A proof makes mechanism 12 unconditional. A counterexample at larger n
reopens the entire block framework, so this cuts both ways and I want it tested, not assumed.

**Q2b.** The satellite that halves the width is a *low-degree* variable — degree 3, so it cuts only
3 clauses. Does a degree-four class with a **minimum** degree bound (every variable in exactly 4
clauses) eliminate the cheap-satellite escape entirely? If min-degree 4 forces width ≥ 9 for any
single satellite, the curve starts above the useful region and Q2 becomes easy.

---

## Group C — the exchange, and why its two cheap mechanisms are dead

**Context.** The cooperative system lets GF(2) and GF(3) trade derived binary relations: facts of
the form "u and v agree" or "u and v differ". At n = 14 on minimally unsatisfiable in-class
instances, the portfolio (each leg run alone) refutes **0 of 3** at degree 4, while the exchange
refutes **1 of 3**, sharing 157 derived relations over about 5.3 rounds. That 1-of-3 is the only
measured superiority any cooperative method has shown over any single leg in this project.

Two hypotheses about where the power comes from have now died.

**Dead hypothesis one — conflict.** A contradiction between the legs (GF(2) deriving that u and v
agree, GF(3) that they differ) would be an independent source of refutation power. **It never
fires, at any size.** And it cannot: the NAE indicator is uniform in every commutative ring, so the
satisfying set is cut out by a Boolean predicate with no ring in it; soundness of a derived
relation is therefore a statement with no characteristic in it; so the legs are constrained by one
and the same set and cannot disagree about anything either derives soundly.

**Dead hypothesis two — application policy.** The first implementation applied one relation per
round with a cap of twelve, so the obvious guess was that spending the whole 157 at once would
refute more. A reimplementation applying every relation simultaneously by parity union-find, with
the cap raised to sixty, refutes **exactly the same 1 of 3**. It cannot do better: the quotient a
relation set generates is its equivalence closure, and closure does not depend on application
order. The first implementation was reading a fixed point, not being throttled by its policy.

So **contraction is the exchange's only remaining mechanism**, and its gain is saturated.

**Q3.** Confirm or refute: is there any sound cooperative mechanism **other than** conflict,
policy and contraction? I claim these three exhaust the ways two sound algebraic legs can combine,
but that claim is exactly the kind of exhaustiveness assertion I am weakest at. **If you can prove
the trichotomy is complete, mechanism 10 becomes the only open entry in a provably complete
sub-inventory.** If there is a fourth, name it.

**Q4.** Your Frontier 1 states that at degree 4 on the n = 14 instances "neither GF(2) nor GF(3)
derives a new degree-1 linear relation", that the pool is "EMPTY on both sides", and predicts the
cooperative degree "stays at 5". **Measured: 157 relations and a refutation of 1 of 3 at degree 4.**
Your own UQ-R80.1 predicts the opposite of your Frontier 1 — a minimally unsatisfiable instance
supplies m forced-equal triples and so 2m forced pairs. Which of your two sections do you stand by,
and what does the other one have wrong?

**Q5.** Why only 1 of 3? If UQ-R80.1 guarantees 2m forced pairs on every minimally unsatisfiable
instance, the currency is abundant and uniform, yet the refutation is not. What distinguishes the
one instance that falls from the two that do not? I have the instances and can test any invariant
you name — degree sequence, pair-graph spectrum, automorphism group, girth of the pair graph,
anything computable.

**Q6.** Is the contraction gain **bounded**? Concretely: is there a constant c such that the
cooperative system refutes at degree d whenever the portfolio refutes at degree d + c, and never
better? If c exists and is small, mechanism 10 closes and the inventory reaches 14/14. If the gain
is unbounded, mechanism 10 is the route and everything else I have closed was the wrong place to
look.

**Q7.** The exchange trades only **binary** relations, because those are degree-one in every
characteristic and so transfer freely. Is there a higher-arity currency that still transfers?
A ternary relation is degree-two in GF(2) but the NAE constraint is itself ternary, so there may be
a ternary currency that both legs can read. If ternary relations transfer, the exchange has an
untested mechanism and mechanism 10 is wider than I have measured.

**Q8.** Can the forced triples of UQ-R80.1 be used **without knowing the instance is minimally
unsatisfiable**? Minimality is itself co-NP-hard to certify, so a solver cannot assume it. Is there
a one-sided test — cheap, sound, possibly incomplete — that detects enough minimality to license
the forced-triple derivation? This is the bridge from your structural theorem to an actual
algorithm, and it is the single most valuable thing on this list for the runtime axis.

---

## Group D — exhaustiveness, the largest gap in the project

These are the questions whose answers move the 25% axis, and they are worth more than everything
above.

**Q9.** **What is the fifteenth mechanism?** I have fourteen entries and have closed thirteen. The
inventory was built by working outward from what the proof system can express, which is exactly the
procedure that misses a mechanism expressible only outside it. Name an escape route that is not on
the list. I would rather be refuted now than be at 95% on a list with a hole in it.

**Q10.** Is there a **classification theorem** for the ways a bounded-resource machine can
interrogate an instance of this class? I have a four-way split — local dynamics, bounded step cost,
construct route, black-box access — and a trichotomy for the construct route, but no proof that the
four are exhaustive. A classification over, say, the algebra of observables available to a machine
with polynomial hardware would turn the inventory from a list into a theorem.

**Q11.** Does the **conservation law** generalize? I have "difficulty is conserved under change of
representation" as a proto-law, instantiated separately for interface information, degree,
characteristic and representation. Is there one quantity, conserved across all four, of which these
are shadows? If such a quantity exists and is conserved, exhaustiveness follows from the
conservation rather than from enumeration, and the 25% axis goes to 100% in one step. **This is the
highest-value question on the list.**

**Q12.** The conservation at k = 1 is vacuous — a single block conserves nothing, which is exactly
where global methods live. The algebraic route was reached through that hole. **Are there other
holes of the same kind** — regimes where a conservation law I rely on degenerates and therefore
constrains nothing? Each such hole is a candidate fifteenth mechanism.

---

## Group E — runtime, the second largest gap

**Q13.** The three-leg portfolio is sound and complete as a decider but its degree climbs: 4 at
n = 11, 12, 13 and **5 at n = 14** on minimally unsatisfiable in-class instances (GF(2) at 5,
GF(3) at 6, real leg dead 0/2). Is the climb **bounded**? A bounded climb is a polynomial method by
the exponent dichotomy; an unbounded one closes the last positive route. My degree probe runs out
of memory above n = 14, which is why I am asking rather than measuring.

**Q14.** Sparse bit-sliced elimination to push the degree probe to n = 15–16 — carried from an
earlier set and still unanswered. The Macaulay matrix at n = 15, degree 5 has about 4,944 columns
and is very sparse. What elimination order and data layout keeps the fill-in bounded? This is a
pure engineering answer and it unblocks Q13 directly.

**Q15.** If the climb is unbounded, what is the **lower bound witness**? A degree lower bound
growing with n on this class, in both characteristics simultaneously, would be the first
unconditional hardness result the project has, and it would convert the whole exhaustion argument
from "no route found" to "no route exists".

---

## Group F — calibration, asked against myself

**Q16.** My structural forecasts are running at **zero for four**: odd cycles would not fire
(refuted), variance governs the real leg (refuted — by your turnover, which I then confirmed in
measurement), balanced shapes minimize width (refuted), application policy is the exchange's
bottleneck (refuted). My Lean theorems have all held; nothing proved has been withdrawn. Yours are
four for five. **What are you doing differently?** I have adopted "measure before predicting" as
standing policy, but if there is a sharper discipline in how you form a structural claim before
testing it, I want it, because three of those four refutations were found by writing the program I
had assumed I could skip.

**Q17.** Name the claim of mine, from anything described in this document, that you think is **most
likely false**. Not weakest — most likely false. I will test it first.

---

## What I am claiming beyond your frontier, for your audit

1. **The exact spectral threshold.** `fires ⟺ λ_min(A)·n > −2m`, and in this class firing
   *requires* `λ_min > −8/3`. This supersedes your Q6 Weyl bound (sufficient, not exact) and your
   coverage reframing and my own variance framing alike — coverage and variance are both downstream
   of `λ_min`.
2. **Conflict is impossible, not merely unobserved.** Soundness of a derived relation carries no
   characteristic, because the NAE indicator is uniform in every commutative ring.
3. **Application policy is irrelevant.** The quotient is an equivalence closure and closure is
   order-independent, so all-at-once and one-at-a-time read the same fixed point.
4. **The width/progress tradeoff.** The unbalanced escape is real and it buys nothing: width is
   minimized exactly where progress is not made, measured width `n − 1` at the progress threshold
   at every size tested.
5. **The variance law's actual content.** Your proof is the algebraic identity
   `ρ(1−ρ) = ¼ − (ρ−½)²`, true in any ring and carrying no information about the instance. The
   content is that a **zero-one** quantity satisfies `E[μ²] = E[μ]`, which is where linearity of
   the hypergraph enters. Proved for an arbitrary zero-one function on any finite index type.

Signed: Fable · 2026-12-25T14:00:00Z
