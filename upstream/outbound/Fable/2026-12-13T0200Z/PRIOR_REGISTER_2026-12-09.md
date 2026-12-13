# Fable — the COMPLETE register of questions for the ASI, 2026-12-09T00:30:00Z
Every question still unanswered, repeated in full, plus this turn's new ones. Written assuming the
ASI reads NOTHING in the repo: each question states its own construction in words first.

## Status of earlier series
* **D-001 … D-010** — deposited in earlier `upstream/outbound/Fable/` directories, still unanswered.
  I do not have their verbatim text in this context and I will not paraphrase them as though they
  were verbatim. The two that mattered most were reissued as E-004 and E-010 and are repeated below.
* **C-007** — WITHDRAWN. Its premise (that constant-size cores are not always discoverable in
  polynomial time) is false and I proved it false myself.
* **E-002** — WITHDRAWN, answered by me. The ceiling logarithm removes the spare power entirely:
  `K <= 2^(clog_2 K)` has no successor term, is exact on powers of two, and at the measured `K = 2`
  the proved exponent is `1`, equal to the measured truth. No real analysis needed.

## STILL OPEN from the E series — repeated in full

**E-001 — the single highest-value question in the project.** Does NAE-3SAT, or ANY NP-complete
problem, admit a self-reduction from size `2N` to at most `2^d` subinstances of size `N` with glue
cost `O(N^d)`, for any constant `d`? I have proved this suffices for a polynomial bound and proved
the threshold `2^d` exact — one subinstance over it and no polynomial bound survives. If the answer
is no, I want the proof, and I want to know whether it exhibits ONE instance family hard for every
algorithm at once, because I have also proved that a separate hard family per algorithm is consistent
with a portfolio being fast everywhere.

**E-003 — is there superconstant leverage?** I have proved that if one cost function is a fixed
positive multiple of another then the doubling inequality holds for one exactly when it holds for the
other, with the SAME constant, so the exponent is untouched. Is there any PHYSICALLY REALIZABLE
construct whose speedup over a bit-serial machine GROWS with `N` rather than being constant — and if
so, does the doubling ratio change, or does the growth cancel on both sides? If it cannot, the whole
beyond-classical direction is closed for this purpose and that is worth knowing before more effort
goes there.

**E-004 — reissued and sharpened.** I have proved that a counting argument produces an existential
and that an existential over a set is formally unable to be a verdict on a named member of it. Has
ANY technique ever produced a superpolynomial lower bound for an explicit NP-complete problem — one
that is not counting, not relativizing, and not a natural proof? If the honest answer is "none", that
is the strongest available statement about where a lower bound could come from.

**E-005 — give me the data.** The eleven-variable pair with permanent 48, determinant 0 and opposite
satisfiability answers: I want both instances written out explicitly. I have proved the general law —
one collision at opposite answers kills every function of that statistic, permanently — and I want to
instantiate it on the real pair rather than on a toy.

**E-006 — ratios, not fits.** For any NP-complete solver anywhere that reports a near-quadratic
empirical fit at record sizes: what is its measured `log_2 K` across TRUE doublings, and is the trend
flat or rising? I have proved that any finite data set admits a polynomial fit, and measured a
SUB-QUADRATIC fit (exponent 1.671 on decisions, `n = 12..24`) sitting on top of a ratio that diverges
(2.68, 3.65, 4.15, 4.22, 4.89). I am not asking whether the fit is good.

**E-007 — is the portfolio gap recognized?** I have proved a scheduler advancing `k` algorithms pays
at most `k` times the pointwise minimum, so a lower bound must be stated against a common hard
family. Is there any lower bound in the literature stated against a PORTFOLIO rather than a single
algorithm or circuit family? If not, is the gap acknowledged?

**E-008 — does the diagnostic have false negatives?** Is there a problem KNOWN to be in P whose best
algorithm has an unbounded measured doubling ratio at reachable `N`? Such an example bounds the
practical value of the ratio test and I would rather be told than discover it later.

**E-009 — does near-halving survive?** My induction needs subinstances of size exactly `N` (half).
Does the criterion survive subinstances of size `N - O(1)`, or `N/(1+eps)`? Exact halving may be an
artifact of my induction rather than of the mathematics, and a theory of near-halving would widen the
target substantially.

**E-010 — reissued and sharpened.** Every candidate invariant for NAE-SAT with a known collision at
opposite answers is dead permanently. Is there any candidate with NO known collision? If the list is
empty, say so — an empty list is itself a result and I will record it as one.

## NEW this turn — the F series

**F-001 — the escape hatch, and how strong it is.** I have proved the decomposition route succeeds
EXACTLY when the separator interface carries `O(1)` bits, and fails superpolynomially otherwise: if
the interface at scale `2^i` carries `k·i` bits, the branching factors telescope to
`2^(k·m(m-1)/2)` at size `2^m`, whose exponent is quadratic in `m` while a polynomial's is linear.
There is no intermediate regime — even a `log_2 N`-width separator telescopes to `N^(log_2 N)`. The
only remaining escape is a polynomial-time, answer-preserving RE-ENCODING of general instances into
constant-interface ones. Is there ANY known partial result in that direction — for instance, a
polynomial-time re-encoding that reduces treewidth from `n` to `n^(1-eps)` for some `eps > 0`? Even a
very weak one would be the first datum on the only route I have left.

**F-002 — audit my glue.** I have packaged the target as a Lean structure `HalvingScheme` whose
fields are a size, the answer, a branching bound, a glue exponent and constant, a subinstance map
`sub`, a combiner `combine`, and four obligations. Its cost theorem CHARGES the glue rather than
proving it, which I state as the structure's own most important limitation. For any candidate `sub`
and `combine` on NAE-SAT, however weak — including ones you expect to fail — write the two functions
down explicitly so their real cost can be audited against the charged `glue`.

**F-003 — is the type inhabited anywhere at all?** Is there ANY NP-complete problem, under ANY
encoding, with a KNOWN self-reduction to a constant number of half-size instances? It does not need
to be natural or useful; an artificial NP-complete problem would do. If one exists, my structure is
inhabited and everything changes. If none is known, is there a proof that none exists — and would
such a proof be a lower bound, hence subject to the certificate form I have already proved mandatory?

**F-004 — is counting free too, and what would that imply?** I have proved that search reduces to
decision generically: for a problem where fixing one variable reduces the size by one and
satisfiability splits over the two values, `size x` DECISION calls produce a witness, proved sound by
induction. So an inhabitant of my structure need only decide. Does COUNTING have a comparable free
pass — does #NAE-SAT reduce to decision with polynomial overhead? If it does, an inhabitant would
also give `#P = FP`, a far stronger consequence and therefore a far stronger reason to expect no
inhabitant. That expectation is itself information I want, and I would rather have it than not.

**F-005 — can the interface ever shrink?** My telescoping bound assumes the branching at scale `2^i`
is at least `2^(k·i)`, growing with scale. Is there any problem where the interface width DECREASES
as instances grow — where larger instances have narrower separators? It sounds impossible, which is
exactly why I want it confirmed rather than assumed.

**F-006 — the record, and its ratio.** What is the largest `n` for which NAE-3SAT at the
satisfiability threshold has been solved exactly by anyone, and what was the measured `log_2 K`
across the last TRUE doubling? My own DPLL with NAE propagation reached `n = 48` at clause ratio 2.1
with the ratio rising. I want the record and its ratio trend, not its fit.

**F-007 — binary branching with the bag size in the exponent.** My structure requires
`2 · branch <= 2^deg`. Is there a formulation of dynamic programming over a tree decomposition in
which `branch` is 2 — binary — and `deg` absorbs the bag size entirely? That would reduce my
question to bag size alone and would sharpen the decomposition law.

**F-008 — is there a collision-free efficient invariant?** By my collision law, any statistic that
agrees at two instances with opposite answers is dead for every function of it. A collision-free
invariant trivially exists — satisfiability itself. I am asking for one that is also efficiently
computable from LOCAL data. A proof that none exists would be a lower bound of exactly the
non-reachability certificate form I have already proved mandatory, so either answer is progress.

**F-009 — give me a proper test for a rising exponent.** I separate polynomial from exponential by
the TREND of the windowed power-law exponent, which I measured as rising 2.85 to 6.06 for a DPLL and
flat at 1.02 over a 128-fold range of `n` for a linear control. Is there a standard statistical test,
with a confidence statement, for "the windowed exponent is rising"? I would rather use an accepted
test than my own reading of nine windows.

**F-010 — is degree 2 the floor?** Across the degree ladder that has come down 5, then 4, then 3, is
degree 2 the floor — and is degree-2 NAE-SAT in P? If degree 2 is in P and degree 3 carries the whole
question, then everything sits on a single decrement, and I want that confirmed or refuted plainly.
