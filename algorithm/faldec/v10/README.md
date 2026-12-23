# faldec v10 — is §306's surviving window inhabited?
Lean frame: §306, §307 · same class, exhaustive subset enumeration

§306 + v9 leave one window: every block of boundary width at most three. v10 asks whether such
blocks exist, and how large they get.

| n | instances with a block of width ≤ 3 | min width over blocks `|S| ≥ 2` | **largest such block** |
|--:|:--:|--:|--:|
| 9–18 | **20/20 at every size** | 2 at every size | **3 at every size** |

They exist — and they are all tiny. The largest block of boundary width ≤ 3 has size **exactly 3**
at every n from 9 to 18. Constant, not growing.

So an escaping decomposition must use size-three blocks: two boundary variables, one internal. That
escapes §306's conservation on variables (`k·(w−1) = 2N/3 < N`) and is closed instead by §307's
degree cascade — contracting the internal variable replaces `d` clauses by `C(d,2)`, and at the
degree-four ceiling that raises average degree from four to nine in one round.

Together with v9: **both escapes closed on this class.**
