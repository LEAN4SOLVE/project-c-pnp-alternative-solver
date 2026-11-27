import PCBase
noncomputable section
open Real


/-! # §101  [Sonnet] The spectral wording of the maximum principle (claims 086, 087, 096; ledger rows 1486, 1496), for ANY Hermitian matrix. -/

/-- [Sonnet] the smallest eigenvalue of a real symmetric matrix is at most its mean eigenvalue `trace / N`. -/
theorem bset_min_eigenvalue_le_trace_div {N : ℕ} (hN : 0 < N) (H : Matrix (Fin N) (Fin N) ℝ)
    (hH : H.IsHermitian) : ∃ i, hH.eigenvalues i ≤ H.trace / N := by
  by_contra hcon
  push_neg at hcon
  have hsum : H.trace = ∑ i, hH.eigenvalues i := by
    simpa using hH.trace_eq_sum_eigenvalues
  have hlt : ∑ _i : Fin N, H.trace / N < ∑ i, hH.eigenvalues i :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun i _ => hcon i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hsum] at hlt
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  rw [mul_div_cancel₀ _ hNpos.ne'] at hlt
  exact lt_irrefl _ hlt

/-- [Sonnet] claim 087, spectral form: a symmetric matrix of trace `-N λ` has an eigenvalue `≤ -λ`. -/
theorem bset_spectral_trace_neg (N : ℕ) (hN : 0 < N) (lam : ℝ) (H : Matrix (Fin N) (Fin N) ℝ)
    (hH : H.IsHermitian) (htr : H.trace = -(N : ℝ) * lam) : ∃ i, hH.eigenvalues i ≤ -lam := by
  obtain ⟨i, hi⟩ := bset_min_eigenvalue_le_trace_div hN H hH
  refine ⟨i, ?_⟩
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  rw [htr] at hi
  have : -(N : ℝ) * lam / N = -lam := by field_simp
  linarith

/-- [Sonnet] claims 086/087 for the shifted Hessian: if `H` is symmetric with trace `0` (a zero-diagonal Hessian of a multilinear
function), then `H - λ I` is symmetric and has an eigenvalue `≤ -λ`. -/
theorem bset_shifted_spectrum (N : ℕ) (hN : 0 < N) (lam : ℝ) (H : Matrix (Fin N) (Fin N) ℝ)
    (hH : H.IsHermitian) (htr : H.trace = 0) :
    ∃ h : (H - lam • (1 : Matrix (Fin N) (Fin N) ℝ)).IsHermitian, ∃ i, h.eigenvalues i ≤ -lam := by
  have h1 : (lam • (1 : Matrix (Fin N) (Fin N) ℝ)).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  have hs : (H - lam • (1 : Matrix (Fin N) (Fin N) ℝ)).IsHermitian := hH.sub h1
  refine ⟨hs, bset_spectral_trace_neg N hN lam _ hs ?_⟩
  simp [Matrix.trace_sub, Matrix.trace_smul, htr]
  ring

/-- [Sonnet] claim 086, qualified form: a symmetric trace-zero matrix that is not zero has a strictly negative eigenvalue
(otherwise it is positive semidefinite with trace zero, hence zero). -/
theorem bset_trace_zero_nonzero_neg_eigenvalue {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.IsHermitian)
    (htr : H.trace = 0) (hne : H ≠ 0) : ∃ i, hH.eigenvalues i < 0 := by
  by_contra hcon
  push_neg at hcon
  have hpsd : H.PosSemidef := hH.posSemidef_iff_eigenvalues_nonneg.2 hcon
  exact hne (hpsd.trace_eq_zero_iff.1 htr)
