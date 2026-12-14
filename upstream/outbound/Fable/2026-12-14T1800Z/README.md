# faldec v4 — the real-number phase
Date: 2026-12-14 · Ancestor: faldec v3

## New phases
- **Pair-cover closed form** (exact, integer arithmetic): when the signed pair matrix is
  `lam * (J - I)`, the form's minimum is `lam * ((n odd ? 1 : 0) - n) / 2` in pairForm units,
  and crossing `-m` refutes by the four-gap. Decides every Steiner triple system in one step.
- **Spectral lower bound** (float, conservative margin): `pairForm(s) = (1/2) s^T A s ≥ (n/2) λ_min(A)`.
  Declares UNSAT only with clearance 0.5 above `-m`; the four-gap (§293 `pairform_gap`) is what makes
  a modest-accuracy bound decisive. Census cross-checks: zero false refutations.

## Lean theorems this version rests on
- §293 `pairform_law`, `pairform_gap`, `pointwise_bound_refutes` — soundness of any crossing bound.
- §293 `weighted_sos_gives_bound` — certificate format at every degree.
- §293 `approx_error_three_decides` — why approximation with additive error ≤ 3 is exact.
- §289/§290 — elimination phase (inherited from v1–v3).

## Measured (census.txt)
2000 random n=6..14: SAT 270, UNSAT 358 (pc 320, spectral 38), UNDEC 1372, wrong 0.
Fano: UNSAT by pair-cover. STS(13): UNSAT by pair-cover.
Window n=12 (alpha 2.5 / 3.0 / 3.5): 211/211, 423/423, 537/537 UNSAT decided, zero UNDECIDED
(pc degree 4 dominates; spectral catches 3–15 per density).
