/-! # §122  [Sonnet 2026-11-29T05:40:00Z]  ASI NP SHEET 004 (LAYER 38), the remaining provable claims, for EVERY dimension and EVERY number of primes.
  CLAIM 127 / BA-Q9: the determinant of every real skew-symmetric matrix is non-negative, in every dimension (the sheet verifies the 2 x 2
  block only; Mathlib has no Pfaffian, so the identity det = Pf^2 is not claimed beyond dimensions 2 and 4, rows 4127 and 4309).
  CLAIMS 113/116: the phase flow driven by the logarithms of any two or more distinct primes has no closed orbit. -/
noncomputable section

section Skew122
open Matrix

/-- a real skew-symmetric matrix has vanishing quadratic form. -/
theorem s122_skew_quadratic_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) (v : Fin n → ℝ) :
    v ⬝ᵥ (A *ᵥ v) = 0 := by
  have h1 : v ⬝ᵥ (A *ᵥ v) = (v ᵥ* A) ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec]
  have h2 : v ᵥ* A = -(A *ᵥ v) := by
    rw [← Matrix.mulVec_transpose, hA, Matrix.neg_mulVec]
  have h3 : (-(A *ᵥ v)) ⬝ᵥ v = -(v ⬝ᵥ (A *ᵥ v)) := by
    rw [neg_dotProduct, dotProduct_comm]
  rw [h2, h3] at h1
  linarith

/-- `1 + tA` is invertible for every `t ≥ 0` when `A` is skew-symmetric. -/
theorem s122_det_one_add_smul_ne_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) (t : ℝ) (ht : 0 ≤ t) :
    (1 + t • A).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have h0 : v ⬝ᵥ ((1 + t • A) *ᵥ v) = 0 := by rw [hmv]; simp
  have e : v ⬝ᵥ ((1 + t • A) *ᵥ v) = v ⬝ᵥ v + t * (v ⬝ᵥ (A *ᵥ v)) := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [e, s122_skew_quadratic_zero A hA v] at h0
  have h2 : v ⬝ᵥ v = 0 := by linarith
  exact hv (dotProduct_self_eq_zero.mp h2)

theorem s122_det_one_add_smul_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) (t : ℝ) (ht : 0 ≤ t) :
    0 < (1 + t • A).det := by
  have hc : Continuous fun s : ℝ => (1 + s • A).det :=
    (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  by_contra hneg
  have hle : (1 + t • A).det ≤ 0 := not_lt.mp hneg
  have h0 : (1 + (0:ℝ) • A).det = 1 := by simp
  have hmem : (0:ℝ) ∈ Set.Icc ((1 + t • A).det) ((1 + (0:ℝ) • A).det) := ⟨hle, by rw [h0]; norm_num⟩
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht hc.continuousOn hmem
  exact s122_det_one_add_smul_ne_zero A hA s hs.1 hs0

theorem s122_det_shift_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) (s : ℝ) (hs : 0 < s) :
    0 < ((s • (1 : Matrix (Fin n) (Fin n) ℝ)) + A).det := by
  have h : (s • (1 : Matrix (Fin n) (Fin n) ℝ)) + A = s • (1 + s⁻¹ • A) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  rw [h, Matrix.det_smul, Fintype.card_fin]
  exact mul_pos (pow_pos hs n) (s122_det_one_add_smul_pos A hA s⁻¹ (inv_nonneg.mpr hs.le))

/-- CLAIM 127 / BA-Q9 for EVERY dimension: the determinant of a real skew-symmetric matrix is non-negative
(it equals the square of the Pfaffian in even dimension; here no Pfaffian is needed). -/
theorem s122_skew_det_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) : 0 ≤ A.det := by
  have hc : Continuous fun s : ℝ => ((s • (1 : Matrix (Fin n) (Fin n) ℝ)) + A).det :=
    ((continuous_id.smul continuous_const).add continuous_const).matrix_det
  have hlim : Filter.Tendsto (fun s : ℝ => ((s • (1 : Matrix (Fin n) (Fin n) ℝ)) + A).det) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((((0:ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) + A).det)) :=
    (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ s in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 ≤ ((s • (1 : Matrix (Fin n) (Fin n) ℝ)) + A).det :=
    eventually_nhdsWithin_of_forall fun s hs => (s122_det_shift_pos A hA s hs).le
  have := ge_of_tendsto hlim hev
  simpa using this
end Skew122

section PhaseFlow122
/-- CLAIM 113 / 116 (closed-orbit half): the prime-driven phase flow `θ_i(t) = θ_i(0) + log p_i · t` on the torus has NO closed orbit as soon as
two distinct primes drive it, for any number of further coordinates. -/
theorem s122_prime_phase_flow_no_closed_orbit {K : ℕ} (p : Fin K → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hK : 2 ≤ K) : ¬ ∃ P : ℝ, 0 < P ∧ ∀ i, ∃ z : ℤ, Real.log (p i) * P = z * (2 * π) := by
  rintro ⟨P, hP, h⟩
  have i0 : Fin K := ⟨0, by omega⟩
  have i1 : Fin K := ⟨1, by omega⟩
  have hne : p ⟨0, by omega⟩ ≠ p ⟨1, by omega⟩ := fun e => by
    have := hinj e; simp [Fin.ext_iff] at this
  obtain ⟨b, hb⟩ := h ⟨0, by omega⟩
  obtain ⟨a, ha⟩ := h ⟨1, by omega⟩
  exact s120_primes_no_common_period _ _ (hp _) (hp _) hne P hP a b hb ha
end PhaseFlow122

end
