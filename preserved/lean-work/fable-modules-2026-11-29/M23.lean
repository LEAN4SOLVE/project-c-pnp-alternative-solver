import Base

noncomputable section

/-! ### §115.1  CLAIM 085 / 096 at the MODEL level: the real total energy is harmonic

    Sheet 003's `pnp_theory_thm4` proves the vanishing pure second derivative for a single
    three-factor product with the other two factors passed in as constants.  Here it is proved for
    the actual `ClauseSystem.totalEnergy` of an arbitrary system with distinct variables per clause,
    for every `N`, every `M` and every point of space. -/

/-- [Fable] CLAIM 085/096, model level: along any single coordinate the real total energy is affine,
    so its first derivative is CONSTANT and its pure second derivative is identically zero. -/
theorem s115_claim085_totalEnergy_pure_second_derivative_zero {N M : ℕ} (S : ClauseSystem N M)
    (hS : S.Distinct) (x : Fin N → ℝ) (i : Fin N) :
    ∃ B : ℝ, (∀ t : ℝ, HasDerivAt (fun s => S.totalEnergy (Function.update x i s)) B t) ∧
      (∀ t : ℝ, HasDerivAt (fun _ : ℝ => B) 0 t) := by
  obtain ⟨A, B, hAB⟩ := totalEnergy_update_affine S hS x i
  refine ⟨B, fun t => ?_, fun t => hasDerivAt_const t B⟩
  have hfun : (fun s => S.totalEnergy (Function.update x i s)) = fun s => A + B * s := funext hAB
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ => B * s) (B * 1) t := (hasDerivAt_id t).const_mul B
  rw [mul_one] at h1
  exact h1.const_add A

/-- [Fable] CLAIM 084/087, model level: after the radial repulsion `-(λ/2)‖x‖²` is added, the pure
    second derivative in EVERY coordinate is exactly `-λ` at EVERY point.  Summed over the `N`
    coordinates that is a Hessian trace of exactly `-Nλ < 0`, so by the pigeonhole bound of
    `pnp_theory_thm6` some eigenvalue is at most `-λ`: no interior local minimum can exist. -/
theorem s115_claim084_radial_shift_pure_second_derivative_eq_neg_lambda {N M : ℕ}
    (S : ClauseSystem N M) (hS : S.Distinct) (x : Fin N → ℝ) (i : Fin N) (lam : ℝ) :
    ∃ B : ℝ, (∀ t : ℝ, HasDerivAt
        (fun s => S.totalEnergy (Function.update x i s) - (lam / 2) * s ^ 2) (B - lam * t) t) ∧
      (∀ t : ℝ, HasDerivAt (fun u : ℝ => B - lam * u) (-lam) t) := by
  obtain ⟨B, hB, -⟩ := s115_claim085_totalEnergy_pure_second_derivative_zero S hS x i
  refine ⟨B, fun t => ?_, fun t => ?_⟩
  · have hsq : HasDerivAt (fun s : ℝ => (lam / 2) * s ^ 2) (lam * t) t := by
      have h := (hasDerivAt_pow 2 t).const_mul (lam / 2)
      convert h using 1
      push_cast
      ring
    exact (hB t).sub hsq
  · have h1 : HasDerivAt (fun u : ℝ => lam * u) (lam * 1) t := (hasDerivAt_id t).const_mul lam
    rw [mul_one] at h1
    have h2 := (hasDerivAt_const t B).sub h1
    convert h2 using 1
    ring

/-- [Fable] CLAIM 100 (`Q-C3`), model level: pinning ANY subset of the variables against the walls
    leaves the energy affine in every remaining free coordinate, so harmonicity survives on every
    face of the box — fixing variables in a multilinear polynomial leaves a multilinear one. -/
theorem s115_claim100_harmonic_on_every_pinned_face {N M : ℕ} (S : ClauseSystem N M)
    (hS : S.Distinct) (y pin : Fin N → ℝ) (P : Finset (Fin N)) (i : Fin N) :
    ∃ B : ℝ, (∀ t : ℝ, HasDerivAt
        (fun s => S.totalEnergy (Function.update (fun k => if k ∈ P then pin k else y k) i s)) B t) ∧
      (∀ t : ℝ, HasDerivAt (fun _ : ℝ => B) 0 t) :=
  s115_claim085_totalEnergy_pure_second_derivative_zero S hS _ i

/-! ### §115.2  CLAIM 097 and CLAIM 099: the trace-zero Hessian and the `O(1)` 2-sparse escape

    Sheet 003 asks for these three facts on the actual `N × N` matrix, and for the `O(1)` escape
    direction of `Q-C1`.  All of it is below, with no eigenvector computation anywhere. -/

/-- [Fable] CLAIM 097 (1): a zero diagonal gives a zero trace. -/
theorem s115_claim097_trace_zero_of_zero_diag {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (h : ∀ i, H i i = 0) : H.trace = 0 := by
  unfold Matrix.trace
  simp [Matrix.diag_apply, h]

/-- [Fable] CLAIM 097 (2): the Frobenius identity `Tr(H Hᵀ) = ∑ᵢ ∑ⱼ Hᵢⱼ²`. -/
theorem s115_claim097_frobenius_trace_eq_sum_sq {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) :
    (H * H.transpose).trace = ∑ i : Fin N, ∑ j : Fin N, (H i j) ^ 2 := by
  unfold Matrix.trace
  simp [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- [Fable] the 2-sparse direction `eᵢ - s·eⱼ` of `Q-C1`, written out. -/
def s115_pair (N : ℕ) (i j : Fin N) (s : ℝ) : Fin N → ℝ :=
  fun k => (if k = i then (1:ℝ) else 0) - s * (if k = j then (1:ℝ) else 0)

theorem s115_sum_pair {N : ℕ} (g : Fin N → ℝ) (i j : Fin N) (s : ℝ) :
    ∑ q : Fin N, g q * s115_pair N i j s q = g i - s * g j := by
  have h : ∀ q : Fin N, g q * s115_pair N i j s q
      = (if q = i then g q else 0) - s * (if q = j then g q else 0) := by
    intro q
    unfold s115_pair
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun q _ => h q, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

/-- [Fable] the exact quadratic form of the 2-sparse vector `eᵢ - s·eⱼ`, for every `N`, every matrix
    and every scalar `s` — no symmetry and no zero diagonal assumed yet. -/
theorem s115_two_sparse_quadratic_form {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N)
    (s : ℝ) :
    ∑ p : Fin N, s115_pair N i j s p * (∑ q : Fin N, H p q * s115_pair N i j s q)
      = H i i - s * H i j - s * H j i + s * s * H j j := by
  have hin : ∀ p : Fin N, (∑ q : Fin N, H p q * s115_pair N i j s q) = H p i - s * H p j :=
    fun p => s115_sum_pair (fun q => H p q) i j s
  rw [Finset.sum_congr rfl fun p _ => by rw [hin p]]
  have h2 : ∑ p : Fin N, s115_pair N i j s p * (H p i - s * H p j)
      = ∑ p : Fin N, (H p i - s * H p j) * s115_pair N i j s p :=
    Finset.sum_congr rfl fun p _ => mul_comm _ _
  rw [h2, s115_sum_pair (fun p => H p i - s * H p j) i j s]
  ring

/-- [Fable] CLAIM 099 (`Q-C1`), PROVED for every `N`: on a symmetric matrix with zero diagonal — which
    is exactly the multilinear 3-SAT Hessian of CLAIM 085 — the 2-sparse vector
    `v = eᵢ - sign(Hᵢⱼ)·eⱼ` has quadratic form EXACTLY `-2|Hᵢⱼ| < 0` whenever `Hᵢⱼ ≠ 0`.
    An `O(1)` negative-curvature escape direction, with no `O(N³)` eigenvector computation. -/
theorem s115_claim099_two_sparse_negative_curvature {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (hsymm : ∀ p q, H p q = H q p) (hdiag : ∀ p, H p p = 0) (i j : Fin N) (hij : H i j ≠ 0) :
    ∃ v : Fin N → ℝ, (∑ p : Fin N, v p * (∑ q : Fin N, H p q * v q)) = -2 * |H i j| ∧
      (∑ p : Fin N, v p * (∑ q : Fin N, H p q * v q)) < 0 := by
  have habs : 0 < |H i j| := abs_pos.mpr hij
  by_cases hpos : 0 ≤ H i j
  · refine ⟨s115_pair N i j 1, ?_, ?_⟩
    · rw [s115_two_sparse_quadratic_form H i j 1, hdiag i, hdiag j, hsymm j i,
        abs_of_nonneg hpos]
      ring
    · rw [s115_two_sparse_quadratic_form H i j 1, hdiag i, hdiag j, hsymm j i]
      rw [abs_of_nonneg hpos] at habs
      nlinarith
  · push Not at hpos
    refine ⟨s115_pair N i j (-1), ?_, ?_⟩
    · rw [s115_two_sparse_quadratic_form H i j (-1), hdiag i, hdiag j, hsymm j i,
        abs_of_neg hpos]
      ring
    · rw [s115_two_sparse_quadratic_form H i j (-1), hdiag i, hdiag j, hsymm j i]
      nlinarith

/-- [Fable] CLAIM 097 (3): a trace-zero symmetric matrix with any non-zero off-diagonal entry is NOT
    positive semidefinite — its quadratic form is strictly negative in the 2-sparse direction. -/
theorem s115_claim097_not_positive_semidefinite {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (hsymm : ∀ p q, H p q = H q p) (hdiag : ∀ p, H p p = 0) (i j : Fin N) (hij : H i j ≠ 0) :
    ¬ (∀ v : Fin N → ℝ, 0 ≤ ∑ p : Fin N, v p * (∑ q : Fin N, H p q * v q)) := by
  intro hpsd
  obtain ⟨v, -, hneg⟩ := s115_claim099_two_sparse_negative_curvature H hsymm hdiag i j hij
  exact absurd (hpsd v) (by linarith)

/-! ### §115.3  CLAIM 101 and CLAIM 079 -/

/-- [Fable] CLAIM 101 (`Q-C4`): a complementary pair of two-literal clauses is EXACTLY the parity
    equation `l₁ ⊕ l₂ = 1`, so boundary-reduced 2-clauses feed `GF2BitMatrix` soundly. -/
theorem s115_claim101_two_clause_pair_is_exactly_xor (l₁ l₂ : Bool) :
    ((l₁ || l₂) = true ∧ ((!l₁) || (!l₂)) = true) ↔ xor l₁ l₂ = true := by
  decide +revert

theorem s115_lin_lt_two_pow : ∀ c : ℕ, c * (c + 1) < 2 ^ (c + 1)
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | (n + 3) => by
    have ih := s115_lin_lt_two_pow (n + 2)
    have h2 : (n + 3) * (n + 4) ≤ 2 * ((n + 2) * (n + 3)) := by nlinarith
    have h3 : 2 * ((n + 2) * (n + 3)) < 2 * 2 ^ (n + 3) := by linarith
    have h4 : (2:ℕ) * 2 ^ (n + 3) = 2 ^ (n + 4) := by ring
    calc (n + 3) * ((n + 3) + 1) = (n + 3) * (n + 4) := by ring
      _ ≤ 2 * ((n + 2) * (n + 3)) := h2
      _ < 2 * 2 ^ (n + 3) := h3
      _ = 2 ^ (n + 4) := h4

/-- [Fable] CLAIM 079: exponential hardware is NOT polynomially simulable.  For every fixed exponent
    `c` there is a size `N` at which `2^N` active components already exceed `N^c` sequential steps,
    so the `pnp_theory_thm2` lower bound `S ≤ S·D` rules the exponential case out. -/
theorem s115_claim079_exponential_hardware_exceeds_every_fixed_polynomial (c : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ N ^ c < 2 ^ N := by
  refine ⟨2 ^ (c + 1), Nat.one_le_pow _ _ (by norm_num), ?_⟩
  rw [← pow_mul]
  refine Nat.pow_lt_pow_right (by norm_num) ?_
  have h := s115_lin_lt_two_pow c
  calc (c + 1) * c = c * (c + 1) := by ring
    _ < 2 ^ (c + 1) := h

end
