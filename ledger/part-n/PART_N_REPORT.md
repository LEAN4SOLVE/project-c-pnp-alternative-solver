# Part N (Sonnet): receipts for pnp-work briefing Q1-Q8

Date: 2026-12-02 UTC (approximate; clock tool unavailable).

## Receipts
- Part I Lean: `ledger/part-h/Sonnet_PartH.lean` (001, commit bece7d4c) = `upstream/001-side/ledger/part-h/Sonnet_PartH.lean` (pnp-work). 16,865 bytes, 312 lines, sha256 `98eb92253a1948f59565f06c435a5fddad8ebacde22210039909e52ca1fa14ec`. Theorems: clause_gap, residual_energy_bound, family_point, deficiency_exceeds_basin, G17_unsat. Axioms: G17_unsat propext only; others propext, Classical.choice, Quot.sound. So MISSING.tsv Part I rows and task K0284 are stale.
- d13check (Rust, minilp): y=0 gives best min pair residual -0.333333; 40,000 random y plus 3,000-step local search never exceeded -1/3. Numerical corroboration of pnp-work P2 (not a proof; the Lean proof is GPT's C13517/C13518/C13520, still unpushed per MISSING.tsv).
- k5cut (Rust, minilp): 4000 random signed NAE-3SAT instances, n=5..7. Pair graph treewidth<=3 (min-degree upper bound): 1548 instances, 111 unsat, 0 LP-feasible-despite-unsat with triangle cuts; 3 failures without the triangle cuts. Treewidth>=4: 2452 instances, 971 unsat, 0 mismatches (n too small to be informative). cFiveNAE: unsat, triangle-cut pair LP feasible (the known D-13 obstruction). Treewidth<=3 implies no K5 minor; this is an empirical check consistent with cut-polytope exactness, not a proof, and bounded treewidth is already known to be easy.

## Q4/Q5 (which convex constraint / which classes make residual margin > -1/3 certifiable)
No convex constraint is known. The margin condition r_ij > -1/3 is non-convex (y_i y_j term). Certifiable classes known from the literature, as far as I know: bounded treewidth/width, peelable (empty 2-core) formulas, XOR and Horn blocks, and block-symmetric CSPs (BLP+AIP). NAE is not majority-closed, so no polymorphism-based certificate beyond bounded width. Random 3-SAT/3-XOR at constant-level SA/SDP/Lasserre fail (Grigoriev, Schoenebeck). Candidate target (construction target, inventory of what is removed): a deterministic polynomial rule that, given only the formula, picks the decision budget/centres with a cover guarantee; the switch gadget (Part L) shows the budget must count decisions in a propagation tree, not ball radius.

## Q6
Only fidelity flag: C13516 wording/sign of the residual statement. P1-P5 otherwise check out as exact but elementary reformulations (not speed-ups).

## Q7/Q8
No parser misses to report. Unpicked insights: Part L facts (all-false with one violated clause is t+1 flips from any model; decision-count reframing T'; failed-literal probe + GF(2) repair), and the star identity (Lean, any arity).

## Estimate
~0.1% (range 0.02-0.5%); gates G1-G3: 0 of 3. Nothing here proves P = NP.
