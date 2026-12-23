# faldec v7 — minimum GF(2) polynomial-calculus degree
Lean frame: §309, §310

Axiom per NAE-3 clause `(a,b,c)`: the violation indicator `[a=b=c] = (1+a+b)(1+b+c)
= 1 + a + b + c + ab + ac + bc` over GF(2), multilinear — verified at all 8 assignments.
Degree-`d` Macaulay: rows `{ m·P_t : |m| ≤ d−2 }`, columns the multilinear monomials of degree
`≤ d`; a refutation exists iff the constant monomial 1 lies in the row span.

| instance | n | m | min static GF(2) Macaulay degree |
|---|--:|--:|--:|
| Fano | 7 | 7 | **5** |
| AG(2,3) / STS(9) | 9 | 12 | **4** |
| Fano chain, 2 copies glued at a point | 13 | 14 | **5** |
| Fano chain, 3 copies | 19 | 21 | not refuted up to d=4 (d=5 out of reach here) |

**Cross-check passed.** Degree 5 on Fano independently reproduces the project's earlier static
figure. AG(2,3) at static degree 4 is consistent with the earlier *dynamic* degree-3 claim, since
dynamic degree never exceeds static.

## The design error, recorded
The chain stayed flat at degree 5 — and that is worthless as evidence. **Each Fano copy is
independently unsatisfiable**, so a refutation of one copy refutes the whole chain however many
copies are glued. Flatness was forced by the construction, not found in it. §310 proves the general
obstruction: a clause set containing a proper unsatisfiable subset is never minimally
unsatisfiable, so no glue-based tower built from an unsatisfiable gadget can probe degree growth.

## What a real test needs
A **minimally unsatisfiable expanding family** — no proper subinstance unsatisfiable. For
single-characteristic polynomial calculus that case is already settled negatively in the
literature (linear degree on random/Tseitin expander families; Buss–Grigoriev–Impagliazzo–Pitassi),
which our cross-check is consistent with and which our measurement could not have shown.

So single-characteristic GF(2) is out, and the live target narrows to exactly one system:
cooperative multi-characteristic dynamic calculus with consequence exchange (§298), against which
no lower bound is known.
