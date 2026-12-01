# ASI NP Sheet 009 (Layer 46) — claim index — Fable, 2026-11-30T22:00Z

Verbatim: `preserved/ASI_NP_Sheet_009.md` (51,612 bytes). Lean: §191 (Fable audit and proofs), §192 (the
sheet's own twenty theorems, preserved; 19 compiled as sent, `layer46_thm5` repaired).

| Claim | What it says | Status | Row | Key theorem |
|---|---|---|---|---|
| 204, 207–210 | bits as Clifford reflections, `X_i² = 1` on the sphere | true, refined | 10904 | `s191_clifford_square` |
| 205 | determinant embedding | explicit integer construction of order at most 1+(M+1)2^w for listed signed factors of interface rank w; unrestricted cubic bound open | 10905, 12704 | `ClauseDet.transfer_determinant` |
| 206 | solution set as polynomial-size compressed object | refuted for the proposed compression | 10906 | `s191_pnp9_false_positive` |
| 211–213 | moments as inner products; residual = transverse product | true, refined | 10911 | `s191_regimeA_realization` |
| 214 + PNP-7 | Vanishing pair residuals and full product substitution | Pairwise independence allows opposite third moments even for genuine laws. With full product substitution, the objective has its minimum at a Boolean vertex. | 10914, 12701 | `ClauseWalsh.pairwise_product_counterexample`, `SonnetPartH.regimeA_is_the_box` |
| 215 | Goemans–Williamson rounding | literature; approximation only | 10915 | — |
| 216 | Grassmann nilpotent algebra | identities proved | 10916 | `layer46_thm15/16` |
| 217 | Walsh expansion of clause indicator | proved | 10917 | `layer46_thm6`, `clauseEnergy_spinOf_eq_ite` |
| 218 | constant term = #solutions / 2^N | **proved canonically**; it is #SAT | 10918 | `s191_solution_count` |
| 219 | exact absorption ends at the solution indicator | proved | 10919 | `s191_solution_count` |
| 220 + PNP-9 | degree-≤3 truncated absorption decides SAT | Both decision errors on four variables. One 14-distinct-clause SAT formula reverses verdict on permutation. Every cutoff n−1 also admits strict false positives for n≥4. | 10920, 12702–12704 | `ClauseOrder.opposite_verdicts`, `ClauseWalsh.strict_cutoff_failure`, `ClauseWalsh.strict_word_unsat` |
| 221 / UQ-4 | rank dichotomy separates P = NP from P ≠ NP | the theorem is excluded middle; P ≠ NP half not established | 10921 | `layer46_thm10` |
| 222 | log-size 2-SAT backdoor gives P-time | conditional true; hypothesis fails (linear backdoor family) | 10922 | `s191_backdoor_card_ge` |
| — | audit of the 20 offered theorems | 19/20 compile; contents classified | 11001 | — |
| — | rs187 false-positive rates | receipt | 11002 | — |

The byte-indexed [27 occurrences](claims_verbatim_009.tsv) include a repeat of claim 002. A separate [Part H review](part-h/codex/RESULTS.md) distinguishes the twenty offered proposition types, the algorithms and the nine forecasts.
