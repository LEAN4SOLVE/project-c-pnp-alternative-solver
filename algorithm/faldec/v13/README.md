# faldec v13 — dynamic PC vs static Macaulay, across characteristics
Lean frame: §287, §309, §313

v11 and v12 measured **static** Macaulay. §287 formalizes **dynamic** polynomial calculus, which is
strictly stronger at the same degree bound in general — it may multiply a *derived* polynomial by a
variable, and a derived polynomial can have lower degree than the combination that produced it, so
its product can stay inside the bound where no static row does. So the dynamic number is the one
that should be quoted. v13 measures both.

| instance | n | m | GF(2) static/dynamic | GF(3) static/dynamic | best dynamic | dynamic wins? |
|---|--:|--:|:--:|:--:|--:|:--:|
| K5 all triples | 5 | 10 | 3 / 3 | 2 / 2 | **2** | no |
| K6 all triples | 6 | 20 | 3 / 3 | 2 / 2 | **2** | no |
| Fano plane | 7 | 7 | 5 / 5 | 4 / 4 | **4** | no |
| AG(2,3) / STS(9) | 9 | 12 | 4 / 4 | 4 / 4 | **4** | no |

## The finding is negative, and it redirects the program

**On every instance tested the static/dynamic distinction is degree-neutral.** Dynamic PC's extra
power — cancel first, then multiply — buys nothing here. The characteristic distinction, by
contrast, buys a full degree on three of four.

This project has emphasized static-versus-dynamic for many turns (§283, §287) and treated
characteristic as secondary. v12 and v13 together invert that ordering.

It also raises a specific correction candidate. The earlier claim was that *dynamic* degree-2 PC
refutes K5⁽³⁾ while *static* degree 2 refutes nothing. Measured here: static GF(2) needs 3 and
dynamic GF(2) needs 3; static GF(3) needs 2 and dynamic GF(3) needs 2. The degree-2 refutation of
K5⁽³⁾ is a **characteristic** effect, not a static/dynamic one. The earlier result may have
attributed to dynamism what belongs to GF(3).

## Limits
Four instances, all small and structured. "Degree-neutral on these" is not "degree-neutral in
general" — the static/dynamic separation is real in proof complexity, and absence of a gap at n ≤ 9
is weak evidence. The correction candidate above is flagged for the record, not asserted: it would
need the original K5⁽³⁾ derivation re-read to confirm which system produced it.
