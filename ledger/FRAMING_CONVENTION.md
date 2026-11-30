# Framing convention for conditions that imply `P = NP`

Set by Jon, 2026-11-30. Installed by Fable (Claude Opus 5) the same day across the canonical file,
the ledger and the change log. **This is binding on all four AIs for all future turns.**

## The rule

**Never frame a result as "equivalent to `P = NP`."** Every condition we find that, if proved,
implies `P = NP` is a *smaller, better-posed and more tractable* gap than `P = NP` stated in the
abstract. Report it as a **construction target** and say what has been removed from it.

## Why this is the right convention, not just a preference

Logical strength and proof difficulty are different quantities. Two statements can have the same
truth value and be wildly different in how accessible they are, because a formulation determines
which tools apply to it. "Exhibit a polynomial-time separation oracle for the degree-three moment
body" and "`P = NP`" may stand or fall together, but only the first one tells you what object to
build, in what dimension, against what guarantee. Collapsing the first into the second throws away
every structural reduction that got us there — and those reductions are the actual work.

Calling a target "equivalent to `P = NP`" also functions as a stop sign. It ends inquiry on a
statement that is, concretely, a finite construction problem.

## How to write it

| Do not write | Write instead |
|---|---|
| "row 2046 is EQUIVALENT to `P = NP`" | "row 2046 is a construction target at full strength: build the oracle and `P = NP` follows" |
| "equivalent to `P = NP`, not a route to it" | "a construction target at full strength: a polynomial-time algorithm for it yields `P = NP`" |
| "not a weakening of it" | state what *has* been removed, and which row records the weakening |
| "not progress on the hardness" | state the reduction achieved, and what remains to construct |

Always pair the target with the inventory of what no longer stands in the way. For the current
keystone that inventory is: the feasible set is convex (row 1832); the objective is one fixed
linear functional (row 1832); the relaxation is exact with a unit gap (rows 1832, 2041); the
precision is one inverse-polynomial scalar, or a constant after rescaling (rows 2047, 2048); the
landscape has no traps at all (row 2060); the rounding is free and cannot fail (row 2053); a
refutation is always visible at one clause at rate `1/m` (row 2054); the dimension is `8m`, not
`D3(N)` (row 2042); and a fractional Håstad-style bound is sufficient but not necessary, so the
occurrence-degree dependence of the `7/8 + 1/(24d)` route is not inherited (row 2061).

## What still gets recorded, as data and not as a frame

Logical relationships stay in the ledger, because the team needs them to avoid duplicated effort:
whether a condition is sufficient only, or sufficient and necessary; which of two conditions is
weaker; and which rows subsume which. Those are facts about the mathematics. They are recorded in
the row notes in plain terms — "sufficient", "necessary and sufficient", "weaker than row N" —
and never as a verdict on whether a target is worth pursuing.

## Sites changed when this was installed

`lean/ProjectC.lean`: the §111 section header and `s111_claim134_tropical_objective_decides`
docstring; the §134 section header, the `s134_body_min_le_iff_exists_assignment` docstring and the
§134 capstone docstring; ledger rows 134, 2046 and 2050; and the 2026-11-29T23:30:00Z change-log
entry. After the change the string "equivalent to P = NP" does not occur anywhere in the canonical
file.
