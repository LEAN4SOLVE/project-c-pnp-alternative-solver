# faldec v15 — the growing minimally-unsatisfiable family
Lean frame: §310, §314, §315, §316

§310 proved no glue-based tower built from an UNSAT gadget can probe degree growth: each copy is
independently refutable, so flatness is forced by construction. A real test needs a **minimally**
unsatisfiable expanding family. Steiner triple systems are exactly that — every pair lies in exactly
one block, so deleting any block uncovers pairs and the residue is satisfiable — and STS(v) exists
for every `v ≡ 1, 3 (mod 6)`, so the family is infinite.

Every system below was verified pair-by-pair as a genuine STS before being measured.

| system | v | blocks | max degree | GF(2) ≤ 4 | GF(3) ≤ 4 | real | **portfolio min degree** |
|---|---:|---:|---:|:--:|:--:|:--:|---:|
| STS(7) = Fano | 7 | 7 | 3 | — | d = 4 | yes | **2** |
| STS(9) = AG(2,3) | 9 | 12 | 4 | d = 4 | d = 4 | yes | **2** |
| STS(13) | 13 | 26 | 6 | d = 4 | d = 4 | yes | **2** |
| STS(19) | 19 | 57 | 9 | d = 4 | d = 4 | yes | **2** |

Constant at 2 across the family. Cyclic constructions: STS(13) from base blocks {0,1,4}, {0,2,7}
mod 13; STS(19) from {0,1,4}, {0,2,9}, {0,5,11} mod 19.

## The measurement was a pointer, not the result

§316 proves it **for every v**: in an STS every pair is covered once, so the clause form equals the
all-pairs spin sum `P`; the spin identity gives `2P = (Σs)² − v ≥ −v`; with `Q = −m + 4·violated`
and `6m = v(v−1)` that yields

> `24 · violated ≥ v(v − 4)` — strictly positive for every `v > 4`.

So every Steiner triple system is unsatisfiable, the degree-two real certificate proves it uniformly
in v, and the violated count grows quadratically.

## Stated limit
STS(v) has max degree `(v−1)/2`, so only `v ≤ 9` lies inside the degree-four promise class. The
family leaves the class exactly where it becomes an interesting growth test. This proves the real
lens handles an infinite minimal family at constant degree; it leaves open whether the **target
class** contains a growing minimal family — now a sharp question, since Steiner systems cap at
`v = 9` under degree four.
