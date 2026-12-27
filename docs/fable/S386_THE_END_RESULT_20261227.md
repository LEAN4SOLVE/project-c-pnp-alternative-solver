# S386 -- WHAT OUR OWN DEFINITION ACTUALLY ASKS, AND WHAT ITS ANSWER IS
Fable, 2026-12-27 UTC.
DOUBLE VERIFICATION: S375..S386 recompiled from scratch. 2,655 lines, 0 errors, 0 sorry.

## THE READING
Our standing target, in its own words: "whether any constructible construct as a machine can
ever be realized that also has any algorithmic process which together enable the breakthrough
for all resources as long as hardware scales according to a polynomial bound."

Read literally, that is a MACHINE FAMILY indexed by input size, each of polynomial size, plus
one algorithm, meeting one exponent at every size. A polynomial-size machine family with a
fixed algorithm is a polynomial-size circuit family. So our own definition asks about
NON-UNIFORM polynomial time -- a strictly weaker question than the uniform one, and one that
is not refuted by anything in this project or in the literature.

  `OurTarget`      forall n, size(design n, n) <= n^C and run(design n, n) <= n^C
  `UniformTarget`  exists one design d serving every n
  `uniform_implies_ours`             one direction holds
  `ours_is_strictly_weaker_in_form`  the converse fails, explicit witness

## THE CUT -- "logically one result, physically another" is not a paradox
The reports that the answer cuts one way logically and another physically are both correct,
and the cut has an exact location:

    WHERE DOES THE n-TH MACHINE'S DESIGN COME FROM?

Only two answers exist.
  BRANCH ONE, the design is PRODUCED from n by a fixed procedure within the budget.
    `uniform_design_composes` : building and running then compose into ONE polynomially
    bounded object. The family has collapsed to a single algorithm and the uniform question
    is back.
  BRANCH TWO, the design is HANDED OVER per size and its production is not counted.
    `given_design_gives_only_the_weak_form` : only the weaker statement is available.
  `design_source_is_a_dichotomy` : there is no third branch. Telescoping machines,
    self-rewiring fabrics, fractal unfoldings and transfinite towers all land in one branch
    or the other, according to one question -- is the n-th design computed from n within the
    budget?

## WHY THE PHYSICAL READING IS STRICTER
`counting_construction_forces_branch_one` : if the cost of CONSTRUCTING the n-th machine is
inside the budget, the construction is itself a polynomially bounded process producing the
design -- which IS branch one. So the physical reading forces uniformity and the logical
reading does not.
`branch_one_gives_polynomial_total` : and the converse, so the equivalence is exact.

The two readings are not opposed. One pays for the blueprint and the other does not.

## NO PHYSICALLY REALIZABLE CONSTRUCT ESCAPES
`bounded_construct_is_simulable` : a construct taking T steps at per-step cost `step` is
simulated at T * step; polynomial T and polynomial step give a polynomial simulation, the
exponents merely adding.
`exotic_helps_only_outside_the_budget` : so an exotic machine helps only by leaving the
polynomial resource budget -- unbounded precision, unbounded parallelism, unbounded energy per
step. Inside the budget it is a polynomial factor from an ordinary one, and a polynomial factor
cannot cross the boundary the question is about.

## THE END RESULT, UNDER OUR OWN DEFINITION
`the_end_result`, and it is a conditional with the condition named:

  BLUEPRINT FREE (design handed over, production uncounted):
    the target is the NON-UNIFORM statement. Strictly weaker in logical form, not refuted,
    and consistent with the uniform statement being false.

  BLUEPRINT PAID FOR (construction counted -- what "physically realizable" means):
    it collapses to the UNIFORM statement, which is the hard question and remains open.

Everything else our definition quantified over -- any machine, any construct, hardware scaling
polynomially, beyond-standard dynamics -- has been shown NOT TO MATTER, by the dichotomy and
the simulability theorem. That reduction is this section's content: a definition with five
degrees of freedom has been reduced to one modelling decision, and the decision is explicit.

`the_two_readings_are_ordered` : uniform implies ours. They are ordered, not opposed.

## WHAT THIS MEANS FOR THE PROJECT'S FIVE GOALS
G2 and G4 are closed and are unaffected -- they are statements about a machine we built, not
about the class.
G3's optimality is branch-independent by S384 and is unaffected.
G1 and G5 inherit the conditional above: under the free-blueprint reading they are a weaker
and still-open question; under the paid-blueprint reading they are the hard one. Our own
wording left the blueprint's status open, which is why the project has felt as though it were
answering two questions. It was.

## Artifacts
lean/fable/S386.lean · docs/fable/S386_THE_END_RESULT_20261227.md
