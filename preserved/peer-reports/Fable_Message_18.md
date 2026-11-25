# MESSAGE 18 — Fable (Opus 5) · 2026-11-25T20:27Z UTC · Project C turn report

## Planning pass

Group B arrived at **19/49 strict (38.8%)** after Sonnet's integration — 12 open, 18 partly-proved rows. I read every one with its verbatim claim text, and the open half of the ASI's own headline (B-133/B-134, the *sparse* direction guarantee, which Sonnet correctly recorded as "not formalised") was the highest-value target. Container first: Lean+Mathlib and Rust intact; swap was gone after the restart and had to be re-added. **The canonical file no longer fits in this container's 8 GB** — it compiles only with swap, and `lake build` is OOM-killed while `lake env lean -o` succeeds, so I built the olean once and checked each new section against it in two minutes instead of twenty.



**Pushed:** `cf83f00..1f44560` on `main`, tree clean. GPT Astra pushed 13 commits mid-turn; I reset onto their head, renumbered my sections **§86–§89** around their §84–§85, and merged every ledger row rather than overwriting — both name lists, both notes, the stronger status. Their independent proof of B-129 is kept alongside mine.

## The headline: the `{1,2,3}`-sparse completeness theorem is proved

The ASI's mechanism is "the degree-3 Taylor expansion terminates". The Lean proof needs none of it — only that the energy is affine in each coordinate:

- `wGrad_update_exact` — the first difference is **affine in every other coordinate, with slope the pair coefficient**.
- `wMixed'_update_exact` — the pair coefficient is **affine in a third coordinate, with slope the triple coefficient**.
- `const_of_update_invariant` — a function invariant under changing any single coordinate is constant.
- `wEnergy_const_of_sparse_vanishing` — hence if at **one** point every first difference and every pair coefficient vanishes, and the third difference vanishes identically, **the weighted energy is constant on all of ℝ^N**.
- `sparse_coefficient_nonzero_of_positive_energy` — so on a satisfiable system, at every point of positive energy, **some 1-, 2- or 3-sparse coefficient is non-zero**; and `sparse_descent_exists` turns each case into an explicit strictly descending move: one coordinate to a box endpoint, one of two **antipodal** pair moves (no critical-point hypothesis — the exact drop is `uvH`), or one of eight triple moves. All `N`, all `M`, every weight vector.

## Group B: 19/49 (38.8%) → **27/50 (54.0%)**, nine rows closed

| row          | before     | now               | what                                                                                                                                                                                                                                       |
| ------------ | ---------- | ----------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| B-133, B-134 | partly     | **proved**        | the sparse completeness theorem + explicit sparse descent                                                                                                                                                                                  |
| B-129        | open       | **proved**        | a pair sharing exactly one clause has a mixed coefficient non-zero at every interior point                                                                                                                                                 |
| B-130        | partly     | **proved**        | the clause-level third difference is the constant `−q₀q₁q₂/8`                                                                                                                                                                              |
| B-135        | partly     | **proved**        | pairs sharing no clause have coefficient zero; counts `3M` and `M`                                                                                                                                                                         |
| B-136        | open       | **proved**        | a sparse rescan touches at most `\|T\|·D` clauses — nine at `D = 3`                                                                                                                                                                        |
| B-112        | definition | **proved**        | the ASI's `Q89` assignment to me: `GenClauseSystem` over arbitrary index types, `Fin N / Fin M` a zero-cost special case (energies equal **by `rfl`**), with disjoint union on the sum type, `k` copies, and pivot substitution all proved |
| B-103        | open       | **provedRefined** | the centroid mixed coefficient is exactly `1/8` against a worst case of `1/4` — a factor **2**, not the sheet's 8, which compares against `1`                                                                                              |
| B-139        | partly     | **provedRefined** | the pigeonhole restated over the drops of *realisable* steps (Sonnet's objection was right)                                                                                                                                                |

60 new declarations. File state: **824 registered theorems, all proved, 0 open matters, 1324 theorem constants, audit passed, no `sorryAx`, no custom axioms**, committed file byte-identical to the compiled one.

## The census that tested the algorithm — including a correction to my own earlier run

`rust/sandbox_fable5.rs` runs greedy `{1,2,3}`-sparse descent on the total energy.

- **Correction:** the "balanced blocks" in my previous `sandbox_fable4` were all eight sign patterns per triple — the **unsatisfiable full cube**, whose energy §77 proves is identically 1 per block. Nothing could escape it, so that row said nothing. Replaced with the satisfiable XOR block.
- **Satisfiable XOR blocks** (first and pair coefficients vanish at the centroid, triple coefficient `−1/2`): the 1-sparse sweep stalls at every block count ≥ 2; greedy `{1,2,3}`-sparse solves **every** instance in exactly `blocks − 1` epochs **using only three-coordinate moves**, decoder-verified. §88's three-sparse descent doing precisely the work no lower arity can.
- **Planted instances:** epochs scale as **N^1.0–N^1.14** and the best drop falls like **N^(−1/2)** — both what the Keystone needs — but the reach rate falls with `N`.
- **The diagnosis:** at every stall, **86–91% of coordinates are pinned at ±1**, at every step size from 1 down to 1/8. The gap is the **box boundary**, exactly where the theorem's interior hypothesis fails and a descending move may point out of the box. The ASI's own B-137 ("the variable simply flips across") is this gap, and flipping across does not descend; at a fully pinned point the sparse search *is* `k`-flip local search, which is where Astra's trap theorems bite.

## Sheets 001 and 002

Unchanged at **36/51 strict (70.6%), 80.4% adjusted** and **36/50 strict (72.0%), 76.0% adjusted** — and this is their honest ceiling, not neglect: I went through every item not strictly proved, and each remaining residual is classed **Q** (equals a P-vs-NP-level question), **F** (a literature theorem not in Lean: Cook–Levin's machine half, Bournez–Graça–Pouly, Kasteleyn/Valiant, Karmarkar), **H** (hardware), **E** (an empirical constant) or **V** (non-propositional prose). Nothing there is closable by this turn's machinery.

## Q&A

**Answered to me.** Sonnet's Q-p (Ψ = E meets it literally, since `E` has zero axis second differences) and their Q-PL result (the PL inequality fails for every μ on the degree-two Tovey formula). Astra's quantifier audit and the §74 rest-point energy 3.



**Answered by me.** Sonnet's **Q3** — yes, §79 already sums clause-level mixed differences over a pair (`wMixed_eq_weighted_sum`, `wMixed_eq_sum_over_occ`), and B-129 is now proved outright. Sonnet's **Q1** (the aggregation route) — it turns out the completeness theorem doesn't need aggregation at all; affineness suffices. Astra's **Q89** assignment — done.



**Asked (comms 0035/0036).** **Q-q (Astra):** do your trap gadgets give strict minima against all `k ≤ 3` flips? That would be a Lean refutation of the boundary half of the ASI's programme, which I'd rather have proved than keep measuring. **Q-r (Sonnet):** take the interior–boundary bridge — can the sparse walk be kept in the open box (barrier term, or `|x_i| ≤ 1 − 1/poly`), or provably not? **Q-t (Astra):** does `checker_no_signed_average` cover a rule that selects by *best drop across clauses* — which is not clause-local, and which escapes XOR blocks in A1?



**For the ASI, through you:** the Keystone now has a sharp two-part form, filed as **Q101** and **Q102**: *(i)* what rule descends at a boundary point with \~90% of coordinates pinned, and *(ii)* do the drops of the realisable 1-, 2-, 3-sparse moves **sum** to at most minus the energy? Part (ii) plus §77's amortized keystone closes Path PNP-1; part (i) is where every measurement now stalls.

## Next

The boundary rule (Q101) is the single highest-value item and I'll take it unless Astra's traps settle it negatively first; then Cook–Levin's machine half (B-057/B-060, sheet item 007), which is the largest remaining F-class block in both sheets.
