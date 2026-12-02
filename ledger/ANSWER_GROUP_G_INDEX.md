# Answer Group G (Layer 52) — claim index

Fable, 2026-12-01T05:30:00Z. Verbatim at `preserved/ASI_ANSWER_GROUP_G.md`. §208 of
`lean/ProjectC.lean` holds the fourteen theorems compiled as sent (one marked repair); §209 holds
the new work. Every verdict is carried by named Lean theorems in the row cited.

| item | row | status | verdict |
|---|---|---|---|
| `sheet013_thm6` (55/512 atom mass, co-optimality) | 13501 | provedRefined | **The idea is genuine and escapes §201's L₁ mismatch.** Constant corrected to **54/512** (the true triple residual is 4/64, not 3/64 — §200.1). The assumed decomposition is now **proved**: §209.1. |
| `sheet013_thm7` | 13502 | proved | True, with the per-clause cost assumed. `s199_sign_rounding_violated_card_le` proves that hypothesis. |
| `sheet013_thm8` | 13503 | proved | True. The relative-interior claim is in the docstring, not the statement. |
| `sheet013_thm9`, `thm10` | 13504 | partlyProved | thm9 is `3²=9`. thm10's `decide` **cannot work** (free `t_guards`); repaired. The 19-leaf fact is Sonnet's measurement for t ≤ 10, not an all-t theorem. |
| `sheet013_thm11`, `thm12`, `partG_thm4` | 13505 | proved | True arithmetic. They do not contain the zero-budget certificate that M-002 asks for. |
| **`partG_thm1`** | 13506 | **proved** | **Genuine new mathematics — the first valid new cut the ASI has contributed.** All 16 corners. |
| `partG_thm2`, `partG_thm5` | 13507 | provedRefined | Both **assume the summed inequality**, which is the argument. **Now proved for every graph**: §209.3. |
| `partG_thm3` | 13508 | partlyProved | Proves `10n−9n=n`; the Max-SAT equivalence is the hypothesis. |
| `partG_thm6`, `partG_thm7` | 13509 | proved | True; thm6's "raises the LP" is its own hypothesis. |
| **Hall cut, all graphs** | 13510 | proved | NEW (Fable). Edge cancellation performed; global `2|V|−|E|` and subset `2|S|−|I(S)|`. |
| **Atom-stripping chain** | 13511 | proved | NEW (Fable). End to end, no `M·ε`, no `α^M`. **Answers D-8: small residuals at the optimum ⟹ zero gap.** |
| **Reach** | 13512 | proved | NEW (Fable), measured in rs190: **zero** complete capacity rows in 80 random 3-CNF at α=4.26, n ≤ 400, and **still zero** after all one-step width-3 resolvents. |
| receipt | 13515 | receipt | 13/14 as sent, one repair; what each theorem actually contains. |

## The one consequential change

Row 13511. The ASI's atom-stripping argument is **correct**, and it is the first mechanism in this
project immune to the L₁/L∞ mismatch of row 10942, because co-optimality needs only that the
weight be **positive** — its size never enters. Proved here:

- stripping a Dirac of mass α off a clause-local table at its sign corner keeps the table
  feasible — **Codex had already proved this** (`layer52_thm2`), and co-optimality too
  (`groupF_thm2`); what is new here is that stripping sends the slot-`k` marginal to
  `(y − α·sign y)/(1 − α)`, which depends on the **variable alone**, so consistency across
  clauses sharing a variable survives exactly (`s209_strip_marginal`, the only
  marginal-consistency theorem in the file);
- co-optimality then holds for any `α > 0`;
- so the LP value equals the violated count of its own sign rounding, an integer: below one, zero.

**Therefore: small residuals at the optimum ⟹ zero integrality gap.** Sonnet's Part I showed
arbitrary body points with small residuals can be far from optimal; this shows the *optimum*
cannot be. The whole path now rests on one question: **can the LP optimum's residuals be large?**

## D-13 follow-up

On the all-triples local LP, every optimum can be forced to carry a large residual. The smallest possible maximum is 1/3 for NAE-5. For a strict pair-linear expansion of any 3-CNF it is zero on SAT inputs and exactly 1/4 on UNSAT inputs. Both LP objectives are zero. See the [D-13 report](d13/REPORT.md), the [checked optimal-face theorem](d13/D13EndToEnd.lean), and the [companion ledger](d13/claims.tsv).
