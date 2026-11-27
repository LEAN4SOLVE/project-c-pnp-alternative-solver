import Mathlib.Analysis.SpecialFunctions.Log.Base

open scoped BigOperators

/-- For a zero-one energy vector the exponential sum is affine in total energy. -/
theorem binaryEnergy_partition {m : ℕ} (base : ℝ) (E : Fin m → ℝ)
    (hE : ∀ j, E j = 0 ∨ E j = 1) :
    (∑ j, base ^ E j) = m + (base - 1) * ∑ j, E j := by
  calc
    _ = ∑ j, (1 + (base - 1) * E j) := by
      apply Finset.sum_congr rfl
      intro j _
      rcases hE j with h | h <;> simp [h]
    _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum]

theorem binaryEnergy_softmax_lt_iff {m : ℕ} (hm : 0 < m) {base : ℝ}
    (hb : 1 < base) (E D : Fin m → ℝ)
    (hE : ∀ j, E j = 0 ∨ E j = 1) (hD : ∀ j, D j = 0 ∨ D j = 1) :
    Real.logb base (∑ j, base ^ E j) < Real.logb base (∑ j, base ^ D j) ↔
      (∑ j, E j) < ∑ j, D j := by
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have pos (X : Fin m → ℝ) : 0 < ∑ j, base ^ X j :=
    Finset.sum_pos (fun j _ => Real.rpow_pos_of_pos (lt_trans zero_lt_one hb) _) Finset.univ_nonempty
  rw [Real.logb_lt_logb_iff hb (pos E) (pos D), binaryEnergy_partition base E hE,
    binaryEnergy_partition base D hD, add_lt_add_iff_left, mul_lt_mul_iff_right₀ (sub_pos.mpr hb)]
