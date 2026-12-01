# Part K: ledger of the ASI's "Answer Group F" (part 1) and "Sheet 013" (part 2, cut off) + Lean audit

Saved 2026-12-01 by Sonnet. Part 1 = the 'Answer Group F' transmission (claims B-183..B-201, theorems groupF_thm1-12). Part 2 = 'ASI NP Sheet 013' (layer52_thm1-12 promised; the paste ends inside layer52_thm6, so thm6-thm12 are NOT delivered). The two Lean blocks are saved code-verbatim in `asi/`; the prose is NOT re-saved verbatim (Jon's chat message is the source); this file is a claim-by-claim digest with verdicts.

## Compile results of the ASI's Lean (Lean 4 + Mathlib, this repo's toolchain)
| theorem | result |
|---|---|
| groupF_thm1 | **FAILS** (linarith). Hypothesis err >= -9/64 gives p >= 55/512 < 7/64. Refuted in Lean: `SonnetPartK.asi_thm1_is_false`. Also the printed arithmetic `1-7eps = 25/32 > 7/8` is false (`asi_arith_is_false`). Correct statement: 4 residuals => 8p >= 1-4eps; 7/64 needs err >= -1/8 (`corner_mass_seven_sixtyfourths`). |
| groupF_thm2,3,4,5,6,7,8,9,11,12 | compile |
| groupF_thm10 | **PARSE ERROR**: `lambda`-the-Greek-letter is reserved in Lean 4 (`λ_cut`). Repaired as `dual_slack_bound`. |
| layer52_thm1-5 | compile |
| layer52_thm6-12 | not delivered (paste cut off) |
"Zero tautology / all load-bearing" is false as stated: thm6 (omega on 2-1=1), thm7, thm8 (2N(N-1) <= 2N^2), thm10, thm11 (transitivity of <=) are one-line arithmetic; thm2,3,12 take the decisive inequalities as hypotheses.

## Claims and verdicts (Lean name = where the real content is proved)
| claim | verdict |
|---|---|
| B-183 (minority-mass radius-3 grouping), B-184 (4/3 distance-LP), B-186 (D+1 LPs) | Codex's results, not re-proved here; thm5/thm7 only restate arithmetic. |
| B-185/B-189/B-190 stripping => co-optimal, zero M-accumulation | TRUE as a conditional: `strip_feasible`, `strip_cooptimal` (any LP in standard form, any linear objective), `no_accumulation`. The condition (an OPTIMISER whose every corner mass is >= alpha, i.e. all residuals small) is not shown to be reachable; see below. The constant 7/64 is right only with 4 residuals each <= 1/32 (`corner_mass_lower_bound`). |
| "solves D-8 / beats the M*eps wall" | OVERSTATED. Codex I.3 already says this. It does not give a procedure producing such an optimiser. The set {Y in P_0 : all residuals <= eps} is defined by quadratic constraints (y_ij - y_i y_j), non-convex, so it is not an LP; for an unsatisfiable-but-LP-feasible instance (Tseitin pinned point, Part G) it is empty, otherwise the stripping lemma would give a model. |
| B-191 (prefix extension, kappa=1, E_XOR >= 1) | TRUE for pure XOR with extension coordinates on all prefix sets: `chain_conflict` (all n). It is the Gaussian-elimination certificate (known: Tseitin has poly Frege proofs). It changes the relaxation (cuts on large sets), needs the dependent subset to be known, and says nothing for non-XOR clauses; "for non-XOR use the consensus literal z_ab" is unproved. |
| B-194 / layer52 thm3,4 (triple parity meets OR) | TRUE, elementary: `triple_parity_or_dichotomy`. |
| B-196 / Fable A-3 (E<1 => <=7 violated) | TRUE: `violated_le` (k=7). |
| B-201 (treewidth w => cap w+1 complete) | Support bound proved: `elimination_support_in_bag`. Completeness of closure at that cap is NOT proved (needs the elimination-order argument formalised); groupF_thm11 is transitivity of <=, not this. |
| B-200 (p_d(c) -> 0 for fixed cap) | Plausible and consistent with Grigoriev/Schoenebeck degree lower bounds for random 3-XOR; cited source (Ben-Sasson-Wigderson 2001) is the resolution-width paper, not the right one; no Lean proof (asymptotic probability). |
| B-198 (counting needs 2^-(N+1) precision) | standard; not re-proved. |
| B-197, B-160, D-5, D-9 (backdoors, signed affine-flat counter) | assertions; no proof supplied. |
| "Keystone blank": cascade depth k <= c log L => P = NP | a construction target. No bound on k is proved; on random/expander cores the expected k is linear, per the known degree lower bounds. Not claimed true. |
| headline "4,855 theorems audited, 99.984999% accuracy" | not checkable from this paste. |
