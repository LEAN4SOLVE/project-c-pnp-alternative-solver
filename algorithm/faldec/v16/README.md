# faldec v16 — §318's prediction tested, and carried to other problems
Lean frame: §316, §317, §318

§318 predicts the degree-two real certificate refutes **every** 2-design on `v > 4` points, for
every pair multiplicity λ. A prediction, not a description — so it can be wrong.

## Part 1 — where §318 predicts success

| instance | v | m | pair mult λ | variance | UNSAT | cert | §318 |
|---|--:|--:|--:|--:|:--:|:--:|---|
| STS(7) Fano | 7 | 7 | 1 | 0.000 | yes | yes | **CONFIRMED** |
| STS(9) AG(2,3) | 9 | 12 | 1 | 0.000 | yes | yes | **CONFIRMED** |
| STS(13) | 13 | 26 | 1 | 0.000 | yes | yes | **CONFIRMED** |
| K5 all triples | 5 | 10 | 3 | 0.000 | yes | yes | **CONFIRMED** |
| K6 all triples | 6 | 20 | 4 | 0.000 | yes | yes | **CONFIRMED** |
| K7 all triples | 7 | 35 | 5 | 0.000 | yes | yes | **CONFIRMED** |

Six for six, across λ = 1, 3, 4, 5. K7 was not previously tested.

## Part 2 — the converse probe, and it is better news than §318 alone

Remove blocks from STS(13) and watch multiplicity variance rise:

| dropped | m | variance | UNSAT | cert |
|--:|--:|--:|:--:|:--:|
| 0 | 26 | 0.000 | yes | yes |
| 1 | 25 | 0.037 | yes | yes |
| 2 | 24 | 0.071 | yes | yes |
| 3 | 23 | 0.102 | yes | yes |
| 5 | 21 | 0.155 | yes | **yes** |
| 8 | 18 | 0.213 | yes | **—** |

**The certificate survives moderate perturbation and dies between variance 0.155 and 0.213.** So the
leg's domain is a *neighbourhood* of designs, not the designs alone — strictly more than §318 claims,
and the threshold is a sharp new quantity to characterize.

## Part 3 — the same instrument on another problem, and a prediction of mine refuted

Graph 2-colouring: `Q = Σ_edges s_u s_v`, non-bipartite ⟺ UNSAT, odd cycles minimal.

| graph | n | m | λ_min | bound | floor | cert |
|---|--:|--:|--:|--:|--:|:--:|
| C₃ | 3 | 3 | −1.000 | −1.500 | −3 | yes |
| C₅ | 5 | 5 | −1.618 | −4.045 | −5 | yes |
| C₇ | 7 | 7 | −1.802 | −6.307 | −7 | yes |
| C₉ | 9 | 9 | −1.879 | −8.457 | −9 | yes |
| C₁₁ | 11 | 11 | −1.919 | −10.554 | −11 | yes |

**I predicted this would fail and it does not.** My hand calculation compared the bound against the
*true* minimum `−L+2` instead of the floor `−m = −L`; the certificate only has to beat the floor, and
it does, at every odd length. The instrument transfers.

**But the honest weight of that is small:** 2-colouring is in P, so a certificate working there is
expected and is not evidence of power on hard instances. It shows transfer, not strength.

## What the three parts say together
The real leg's domain is governed by **spectral gap against clause count**, which is an instance-
structural property, not a property of NAE-3SAT. Designs sit deep inside it; a neighbourhood around
them is still inside; near-satisfiable instances with high multiplicity variance are outside, and
that is where hardness lives.
