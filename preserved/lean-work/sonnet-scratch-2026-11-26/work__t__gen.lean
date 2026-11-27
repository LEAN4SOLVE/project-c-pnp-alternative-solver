import Mathlib
open Real

/-- core exponential-sum symmetrisation -/
theorem bset_expsum_symm_core {M : ℕ} (w y : Fin M → ℝ) (hw : ∀ m, 0 ≤ w m) {K : ℝ}
    (hK : ∀ m n, |y m - y n| ≤ K) :
    (∑ m, w m) ^ 2 ≤ (∑ m, w m * Real.exp (y m)) * (∑ n, w n * Real.exp (-y n)) ∧
    (∑ m, w m * Real.exp (y m)) * (∑ n, w n * Real.exp (-y n)) ≤ Real.exp (K ^ 2 / 2) * (∑ m, w m) ^ 2 := by
  have hS : (∑ m, w m * Real.exp (y m)) * (∑ n, w n * Real.exp (-y n)) =
      ∑ m, ∑ n, w m * w n * Real.exp (y m - y n) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [sub_eq_add_neg, Real.exp_add]; ring
  have hsw : (∑ m, w m) ^ 2 = ∑ m, ∑ n, w m * w n := by
    rw [sq, Finset.sum_mul_sum]
  have hsym : ∑ m, ∑ n, w m * w n * Real.exp (y m - y n) =
      ∑ m, ∑ n, w m * w n * Real.cosh (y m - y n) := by
    have h2 : ∑ m, ∑ n, w m * w n * Real.exp (y m - y n) =
        ∑ m, ∑ n, w m * w n * Real.exp (y n - y m) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      ring_nf
    have h3 : ∑ m, ∑ n, w m * w n * Real.cosh (y m - y n) =
        ((∑ m, ∑ n, w m * w n * Real.exp (y m - y n)) + ∑ m, ∑ n, w m * w n * Real.exp (y n - y m)) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Real.cosh_eq]
      have : y n - y m = -(y m - y n) := by ring
      rw [this]; ring
    rw [h3, ← h2]; ring
  rw [hS, hsym, hsw, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => ?_
    have := Real.one_le_cosh (y m - y n)
    have := mul_nonneg (hw m) (hw n)
    nlinarith
  · refine Finset.sum_le_sum fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    have h1 : Real.cosh (y m - y n) ≤ Real.exp (K ^ 2 / 2) := by
      refine (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.2 ?_)
      have := hK m n
      have h0 : 0 ≤ |y m - y n| := abs_nonneg _
      have : (y m - y n) ^ 2 ≤ K ^ 2 := by
        rw [← sq_abs (y m - y n)]; exact pow_le_pow_left₀ h0 this 2
      linarith
    have := mul_nonneg (hw m) (hw n)
    nlinarith
