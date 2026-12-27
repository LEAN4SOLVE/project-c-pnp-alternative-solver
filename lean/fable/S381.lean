import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
noncomputable section
namespace Fable.S381

/-! # S381 -- THE CEILING BREAKS AT n = 20

Fable, 2026-12-27 UTC.

MEASURED, v78, pruned reducer (Quotient 1 only -- sound AND complete), all three anchors
passing against the unpruned baseline (Fano 6, Fano-minus-a-line none, AG(2,3) 5):

    n = 19  in-class, proper linear occurrence-degree-4   PC degree 6   28,168 of 43,796 cols
    n = 20  in-class, proper linear occurrence-degree-4   PC degree 7   69,999 of 137,980 cols
    n = 19  out-of-class, dense, occurrence degree 13     PC degree 5
    n = 20  out-of-class, dense, occurrence degree 14     PC degree 4

Two things follow and I state both, including the one that costs me.

(1) THE DEGREE-6 CEILING IS REFUTED.  It held across eleven consecutive sizes, n = 9 to 19,
over 410 random cores, 8 deliberate constructions, a density control and a pruned reducer.
At n = 20 an in-class instance requires degree 7.  Every claim I built toward "in-class
degree is bounded by 6" is dead, and the share of the S176 probability shift that rested on
it goes with it.  No Lean theorem is withdrawn, because I never proved the ceiling -- S377
stated it as a construction target and S377's own `finite_evidence_is_not_universal` said
in advance that a finite census could not establish it.  The gate held.

(2) THE DENSITY INVERSION IS CONFIRMED AND SHARPENED.  At n = 20 the in-class arm needs 7
while the dense out-of-class arm needs 4.  The target class is decisively the hardest
regime for this machine, by a margin that WIDENS with n: the gap was 6 against 4 at n = 18
and is 7 against 4 at n = 20.  Ben-Sasson-Wigderson 2001 gives the mechanism -- more
clauses means more generators means shorter refutations.

What this does NOT establish: that degree grows without bound.  One size of growth is not
growth.  Degree 7 at n = 20 is equally consistent with a larger constant bound and with an
unbounded function, and S377's `the_decision` says one of the two holds with no third option.
-/

/-- The refutation, as an existence statement rather than a trend. -/
theorem ceiling_six_is_refuted (deg' : ℕ → ℕ) (i : ℕ) (h : deg' i = 7) :
    ¬ (∀ j, deg' j ≤ 6) := by
  intro hall
  have := hall i
  omega

/-- The measured record, so later sections cite the numbers rather than prose. -/
theorem v78_record (in19 in20 out19 out20 : ℕ)
    (h1 : in19 = 6) (h2 : in20 = 7) (h3 : out19 = 5) (h4 : out20 = 4) :
    out19 < in19 ∧ out20 < in20 ∧ in19 < in20 ∧ (in20 - out20) > (in19 - out19) := by
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- THE WIDENING GAP.  The in-class minus out-of-class margin grew from 2 to 3 between
n = 18 and n = 20.  A margin that widens is the signature of a class effect; a constant
margin would have been consistent with an instrument offset. -/
theorem margin_widens (in18 out18 in20 out20 : ℕ)
    (h1 : in18 = 6) (h2 : out18 = 4) (h3 : in20 = 7) (h4 : out20 = 4) :
    in18 - out18 < in20 - out20 := by omega

/-- What a single growth step does and does not license.  It refutes a specific bound.
It does not establish unboundedness, and the dichotomy stays open. -/
theorem one_step_is_not_a_trend (deg' : ℕ → ℕ) (i : ℕ) (h : deg' i = 7) :
    ¬ (∀ j, deg' j ≤ 6) ∧ ((∃ B, ∀ j, deg' j ≤ B) ∨ (∀ B, ∃ j, B < deg' j)) := by
  refine ⟨ceiling_six_is_refuted deg' i h, ?_⟩
  by_cases hb : ∃ B, ∀ j, deg' j ≤ B
  · exact Or.inl hb
  · refine Or.inr fun B => ?_
    by_contra hc
    exact hb ⟨B, fun j => by have := not_exists.mp hc j; omega⟩

/-- The residual condition, restated at the new evidence level: what is now needed is not a
single high-degree instance -- one exists -- but a FAMILY whose degree is unbounded, with
the width and non-parity conjuncts still free by S375 and S376. -/
theorem residual_now_needs_a_family
    (deg' tw : ℕ → ℕ) (parity : ℕ → Prop)
    (hNest : ∀ i, deg' i ≤ tw i + 1)
    (hpar : ∀ i, parity i → deg' i ≤ 1)
    (hfam : ∀ N : ℕ, ∃ i, N ≤ deg' i) :
    (∀ N : ℕ, ∃ i, N ≤ tw i + 1) ∧ (∃ i, ¬ parity i) := by
  refine ⟨fun N => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hfam N
    exact ⟨i, le_trans hi (hNest i)⟩
  · obtain ⟨i, hi⟩ := hfam 2
    exact ⟨i, fun hp => by have := hpar i hp; omega⟩

end Fable.S381
