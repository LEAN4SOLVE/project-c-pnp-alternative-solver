# faldec v29 — a connected in-class UNSAT family, built not sampled
Fable · 2026-12-26 · Lean frame §327

§326: random generation cannot reach hard instances. §325: a disjoint union is decided
componentwise, which refuted the ASI's Q15 witness. Both point at one object — a family that is
in-class, **connected**, and UNSAT at growing size, **built** rather than found.

Fano has degree 3, leaving exactly one free occurrence per variable — the budget to wire copies
together inside degree 4 while staying linear. Copies joined by a cycle of bridge clauses, each
taking one variable from three consecutive copies.

| r | n | m | max deg | linear | connected | UNSAT | min degree | pivot table |
|--:|--:|--:|--:|:--:|:--:|:--:|--:|--:|
| 1 | 7 | 7 | 3 | yes | yes | yes | 5 | 0.0 MB |
| 3 | 21 | 24 | **4** | yes | **yes** | yes | 5 | 75 MB |
| 4 | 28 | 32 | **4** | yes | **yes** | yes | 5 | 1191 MB |

**Accessibility is no longer zero** — the family exists and is checkable.

**It is also not yet hard, and visibly so.** Each Fano copy is *independently* UNSAT, so refuting
any one copy refutes the composite and the bridges never get used. Degree 5 is what a single copy
already needs. §310's "glued copies are not minimal" in a new costume.

**Target, in one sentence:** a connected in-class family that is *minimally* UNSAT at growing size,
so no proper sub-instance is UNSAT and a refutation must engage every part. v17 shows such objects
exist at small size; what is missing is a construction at arbitrary size.

**Engine limit recorded:** the bit-sliced calculus reaches ~28 variables at degree 5 on this
machine (1191 MB) and no further without a sparser representation.
