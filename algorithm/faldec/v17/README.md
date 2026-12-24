# faldec v17 — does the promise class contain a growing minimally-unsatisfiable family?
Lean frame: §310, §318, §319 · **the hinge question**

Minimal unsatisfiability needs `m > n`; degree four caps `m ≤ 4n/3`; the window `n < m ≤ 4n/3` is
nonempty. Random search inside it:

| n | m | generated | UNSAT | **minimal** | example pair-variance |
|--:|--:|--:|--:|--:|--:|
| 9 | 10 | 3000 | 2749 | **2749** | 0.139 |
| 9 | 11 | 1964 | 1964 | **1964** | 0.076 |
| 10 | 11 | 3000 | 64 | **47** | 0.196 |
| 11 | 12 | 3000 | 35 | **23** | 0.226 |
| 11 | 13 | 3000 | 280 | **172** | 0.206 |
| 12 | 13 | 3000 | 3 | **2** | 0.242 |
| 13 | 15 | 3000 | 7 | **5** | 0.244 |
| 14 | 18 | 3000 | 24 | **1** | 0.241 |
| 15 | 19 | 3000 | 9 | **2** | 0.248 |

**Answer: yes.** They exist at every n from 9 to 15, and **pair-multiplicity variance rises with n**
— 0.139 → 0.248. v16 found the real certificate dies above variance ≈ 0.21, so this family sits
outside the real leg's domain from about n = 11 onward.

## A correction that fell out
**AG(2,3) is NOT minimally unsatisfiable** — it contains a proper UNSAT subset. §316 and §318
described it as minimal. Among the project's named instances only **Fano** is both in-class and
minimal.
