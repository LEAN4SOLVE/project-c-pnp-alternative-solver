# S387 -- THE BRIDGE TO THE STANDARD STATEMENT, AND THE SUBCASE LATTICE
Fable, 2026-12-27 UTC. Lean: 0 errors, 0 sorry.

No reluctance and none warranted. The standard statement is a mathematical question and this
framework connects to it by two implications, one free and one costing exactly two hypotheses.

## PART A -- THE TWO BRIDGES, AND THE ASYMMETRY
`negative_bridge_is_free` : a Turing machine IS a machine, so if no machine under any algorithm
meets the bound, no Turing machine does. The quantifier does all the work and no further
hypothesis is needed.
`positive_bridge_costs_two_hypotheses` : a positive result transfers only given (i) polynomial
simulability of the exotic machine and (ii) uniformity of the family -- exactly the two things
S386 isolated. Then time on the standard model is at most n^(C+E), the exponents adding.
`the_bridge_asymmetry` : both directions in one statement.

CONSEQUENCE, stated plainly: a NEGATIVE resolution in our framework settles the standard
statement outright. A POSITIVE one settles it only after S386's blueprint question is answered
in the paid direction. That asymmetry is itself a result and it tells us which branch is
cheaper to cash out.

## PART B -- NINE SUBCASES, TWO CLASSES
    Uniform    : exists a, forall n, good a n
    NonUniform : forall n, exists a, good a n
`uniform_le_nonuniform`, `nonuniform_not_le_uniform` : two levels, provably distinct.

    A1 one algorithm, one machine          `subcase_fixed_pair`              UNIFORM
    A2 algorithm per size                   `subcase_any_family`              NON-UNIFORM
    A3 machine per size                     `subcase_any_family`              NON-UNIFORM
    A4 both per size                        `subcase_any_family`              NON-UNIFORM
    A5 self-modifying, bounded depth        `subcase_bounded_self_modification` UNIFORM
    A6 self-modifying, depth reads n        `subcase_depth_reads_n`           NON-UNIFORM
    A7 randomized                            Part C below                      NON-UNIFORM
    A8 nondeterministic                      not a realizable machine          excluded
    A9 advice or oracle per size            `subcase_advice`                  NON-UNIFORM

`the_lattice_has_two_levels` : an exhaustive treatment has TWO entries, not nine, and every
further variation anyone proposes is classified by one question -- does the object depend on n?

## PART C -- RANDOMIZATION IS NOT A THIRD CLASS
`averaging_gives_one_good_choice` : if the total number of (input, bad random string)
incidences is below the number of random strings, some SINGLE string is good for EVERY input.
Proved by union-bound counting over finite sets, not cited.
`good_choice_exists_when_errors_are_small` : the amplified form actually used -- at most `b`
bad strings per input and `k` inputs, a good string exists once `k * b` is below the string
count.
That is the counting core of the classical result placing randomized polynomial time inside
non-uniform polynomial time, and it is why randomness adds no level to the lattice.

## PART D -- THE LADDER
`the_ladder` : reading left to right gives the positive route (simulability, then uniformity,
then the standard model); reading the contrapositive right to left gives the negative route,
which carries for free. Both routes terminate at the standard statement.

## PART E -- WHAT REMAINS, EXHAUSTIVELY
NO LONGER NEEDED, each discharged by a named theorem: exotic machines (S386 Part D),
self-modifying and telescoping rule systems (Part B, S385), randomization (Part C), the finite
horizon (S385), the bounded-structure subclass (S385), the member count (S375 Cook-Reckhow),
the characteristic ladder's gain side (S384).
STILL NEEDED, and nothing else: either a single object meeting the bound at every size, or a
proof that none does. `what_remains` states the dichotomy; `standing` records that both
branches are open and every structural reduction around them is closed.

## THE MACHINE IS NOT PROBLEM-SPECIFIC -- v83
Every prior measurement was on one problem. A machine claimed general must be shown general.
The SAME bucket-contraction core -- one bit per entry, elimination by OR, the semiring
homomorphism n |-> (n>0) -- was run on:

    3-COLOURING        domain 3, adjacent vertices differ
    VERTEX COVER <= k  domain 2 with a cardinality budget carried through the sweep
    INDEPENDENT SET >= k  domain 2, the complementary budget

    decisions compared : 36
    exact agreement with brute force : 36 / 36

Two different domain sizes and a cardinality constraint carried through elimination. The core
is not NAE-3SAT-specific: what transfers is the homomorphism, and it transfers because it
REFLECTS ZERO, independently of the constraint language. S382 `emulation_composes` then
extends this to any program built from these primitives, at any length.

## Artifacts
lean/fable/S387.lean · algorithm/faldec/v83/npsuite.rs · docs/fable/V83_NPSUITE_OUTPUT.txt
