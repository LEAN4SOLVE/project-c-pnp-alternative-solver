/-- The trace is the sum of the diagonal, including in dimension zero. -/
theorem np003_trace {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (hd : ∀ i, H i i = 0) : H.trace = 0 := by
  simp [Matrix.trace, Matrix.diag_apply, hd]

theorem np003_frobenius {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) :
    (H * H.transpose).trace = ∑ i, ∑ j, H i j ^ 2 := by
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pow_two]

/-- An explicit negative-curvature direction. The branch chooses its second sign. -/
theorem np003_pair_curvature {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) (hii : H i i = 0) (hjj : H j j = 0)
    (hs : H j i = H i j) (hn : H i j ≠ 0) :
    let s : ℝ := if 0 < H i j then -1 else 1
    let v := Pi.single i (1 : ℝ) + Pi.single j s
    v ⬝ᵥ H.mulVec v = -2 * |H i j| ∧ v ⬝ᵥ H.mulVec v < 0 := by
  dsimp only
  generalize he : (if 0 < H i j then (-1 : ℝ) else 1) = s
  have hform : (Pi.single i (1 : ℝ) + Pi.single j s) ⬝ᵥ
      H.mulVec (Pi.single i 1 + Pi.single j s) = 2 * s * H i j := by
    simp [Matrix.mulVec_add, add_dotProduct, dotProduct_add, Matrix.mulVec,
      single_dotProduct, dotProduct_single, hii, hjj, hs] <;> ring
  rw [hform]
  by_cases hp : 0 < H i j
  · simp [hp] at he
    rw [← he, abs_of_pos hp]
    constructor <;> linarith
  · have hm : H i j < 0 := lt_of_le_of_ne (le_of_not_gt hp) hn
    simp [hp] at he
    rw [← he, abs_of_neg hm]
    constructor <;> linarith

theorem np003_hessian_not_psd {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) (hd : ∀ k, H k k = 0) (hs : H j i = H i j)
    (hn : H i j ≠ 0) : ¬ H.PosSemidef := by
  intro h
  let v : Fin N → ℝ := Pi.single i (1 : ℝ) + Pi.single j (if 0 < H i j then (-1 : ℝ) else 1)
  have h0 : 0 ≤ v ⬝ᵥ H.mulVec v := by simpa using h.dotProduct_mulVec_nonneg v
  exact (not_lt_of_ge h0) (np003_pair_curvature H i j (hd i) (hd j) hs hn).2

/-- A complementary residual binary clause pair is exactly a parity constraint. -/
theorem np003_complementary_pair (p q : Bool) :
    ((p || q) && (!p || !q)) = (p ^^ q) := by cases p <;> cases q <;> decide

/-- Every one of these feasible candidates leaves two untouched coordinates.
The probability that both stay false is (1-p)^2. Conditional on that event
the five-variable guard gadget has at least one violated clause. -/
theorem np003_guard_sum_budget (L : ℕ) (p : ℝ) (after : Fin L → ℝ)
    (hlower : ∀ i, (1-p)^2 ≤ after i) :
    ∑ i, ((1-p)^3 + 30*p*(1-p)^2 - after i) ≤ (L : ℝ)*29*p*(1-p)^2 := by
  calc
    _ ≤ ∑ _i : Fin L, (29*p*(1-p)^2) := Finset.sum_le_sum fun i _ => by
      nlinarith [hlower i]
    _ = _ := by simp; ring

theorem np003_no_zero_phase_exclusion : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two

/-- The trace-zero matrix with zero diagonal and ones off diagonal maps (1,1,1)
to twice itself. Ordinary unshifted power iteration can keep positive curvature. -/
theorem np003_power_wrong_sign (H : Matrix (Fin 3) (Fin 3) ℝ)
    (h : ∀ i j, H i j = if i = j then 0 else 1) :
    H.mulVec (fun _ => 1) = fun _ => 2 := by
  ext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, h]

/-- Under the weaker trace-only hypothesis PSD would force every diagonal
to be zero, so a nonzero off-diagonal is impossible. -/
theorem np003_trace_zero_not_psd {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) (ht : H.trace = 0) (hs : H j i = H i j) (hn : H i j ≠ 0) :
    ¬ H.PosSemidef := by
  intro hp
  have hsum : ∑ k, H k k = 0 := ht
  have hd (k : Fin N) : H k k = 0 := by
    have hk : H k k ≤ ∑ a, H a a :=
      Finset.single_le_sum (f := fun a => H a a) (fun a _ => hp.diag_nonneg) (Finset.mem_univ k)
    exact le_antisymm (hsum ▸ hk) hp.diag_nonneg
  exact np003_hessian_not_psd H i j hd hs hn hp

theorem np003_trace_only_pair_counterexample :
    (2:ℝ)+2+(-4)=0 ∧ (2:ℝ)+2-2*|1| > 0 := by norm_num

/-- Antipodal evaluation cancels the odd terms of any cubic on a line. -/
theorem np003_cubic_antipodal (c g q r s : ℝ) :
    min (c+g*s+q*s^2+r*s^3) (c-g*s+q*s^2-r*s^3) ≤ c+q*s^2 := by
  rcases le_total (g*s+r*s^3) 0 with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)
theorem np003_phase_flip (t : ℝ) :
    Real.cos (t + Real.pi) = - Real.cos t ∧ Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := by
  exact ⟨Real.cos_add_pi t, Real.cos_sq_add_sin_sq t⟩

/-- Averaging the actual real eigenvalues rather than assuming a scalar minimum. -/
theorem np003_shifted_eigenvalue {N : ℕ} (hn : 0 < N) (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.IsHermitian) (lam : ℝ) (ht : A.trace = -(N : ℝ)*lam) :
    ∃ i, hA.eigenvalues i ≤ -lam := by
  have hsum : ∑ i, hA.eigenvalues i = A.trace := by simpa using hA.trace_eq_sum_eigenvalues.symm
  have hconst : (∑ _i : Fin N, -lam) = -(N : ℝ)*lam := by simp [neg_mul]
  have nonempty : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0,hn⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le nonempty (hsum.trans (ht.trans hconst.symm)).le
  exact ⟨i, hi⟩
