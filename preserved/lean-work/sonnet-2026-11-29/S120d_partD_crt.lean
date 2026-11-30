/-! # §120 part D: CRT qudit register for every set of primes (claims 104, 121, 122, 126), UNSAT certificates
(123, 124), antipodal Hessian doubling (129), skew determinants (127), log of a product (thm16) -/
section CRT

/-- distinct primes are pairwise coprime. -/
theorem s120_primes_pairwise_coprime {K : ℕ} (p : Fin K → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    Pairwise (Function.onFun Nat.Coprime p) :=
  fun i j hij => (Nat.coprime_primes (hp i) (hp j)).2 (fun h => hij (hinj h))

/-- CLAIM 104/126 for EVERY finite set of distinct primes (not only the first fifteen). -/
theorem s120_crt_primes {K : ℕ} (p : Fin K → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    Nonempty (ZMod (∏ i, p i) ≃+* ∀ i, ZMod (p i)) :=
  ⟨ZMod.prodEquivPi p (s120_primes_pairwise_coprime p hp hinj)⟩

/-- CLAIM 121: one register operation is simultaneously the operation in every prime field (a ring isomorphism). -/
theorem s120_crt_componentwise {K : ℕ} (p : Fin K → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (A B : ZMod (∏ i, p i)) :
    let e := ZMod.prodEquivPi p (s120_primes_pairwise_coprime p hp hinj)
    (∀ i, e (A + B) i = e A i + e B i) ∧ (∀ i, e (A * B) i = e A i * e B i) := by
  intro e
  exact ⟨fun i => by simp, fun i => by simp⟩

/-- CLAIM 122: a polynomial constraint over `ℤ` holds in the single register iff it holds in every prime field. -/
theorem s120_crt_polynomial_filter {K : ℕ} (p : Fin K → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (f : Polynomial ℤ) (x : ZMod (∏ i, p i)) :
    Polynomial.eval₂ (Int.castRingHom (ZMod (∏ i, p i))) x f = 0 ↔
      ∀ i, Polynomial.eval₂ (Int.castRingHom (ZMod (p i)))
        (ZMod.prodEquivPi p (s120_primes_pairwise_coprime p hp hinj) x i) f = 0 := by
  set e := ZMod.prodEquivPi p (s120_primes_pairwise_coprime p hp hinj) with he
  have comp : ∀ i, (Pi.evalRingHom (fun l => ZMod (p l)) i).comp (e : ZMod (∏ i, p i) →+* ∀ i, ZMod (p i))
      (Polynomial.eval₂ (Int.castRingHom (ZMod (∏ i, p i))) x f)
      = Polynomial.eval₂ (Int.castRingHom (ZMod (p i))) (e x i) f := by
    intro i
    rw [Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext_int _ _
  constructor
  · intro h i
    rw [← comp i, h]; simp
  · intro h
    apply e.injective
    funext i
    have := comp i
    simp only [RingHom.comp_apply, Pi.evalRingHom_apply] at this
    exact this.trans ((h i).trans (by simp))

/-- the first fifteen primes. -/
def s120_primes15 : Fin 15 → ℕ := ![2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

theorem s120_primes15_prime : ∀ i, (s120_primes15 i).Prime := by
  intro i; fin_cases i <;> simp [s120_primes15] <;> norm_num

theorem s120_primes15_inj : Function.Injective s120_primes15 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [s120_primes15]

theorem s120_primorial15 : ∏ i, s120_primes15 i = 614889782588491410 := by
  simp [s120_primes15, Fin.prod_univ_succ]

/-- CLAIM 104 as stated: `Z/P₁₅ ≅ F₂ × F₃ × … × F₄₇`, `P₁₅ = 614889782588491410 < 2^64`, and 15 is the largest `K`
that fits (the 16th primorial, `· 53`, exceeds `2^64`); CLAIM 122's constant `1/P₁₅ ≈ 1.6 × 10^{-18}`. -/
theorem s120_claim104 :
    Nonempty (ZMod 614889782588491410 ≃+* ∀ i : Fin 15, ZMod (s120_primes15 i)) ∧
    (614889782588491410 : ℕ) < 2 ^ 64 ∧ 2 ^ 64 ≤ 614889782588491410 * 53 ∧
    (16 : ℝ) / 10 * 10 ^ (-18 : ℤ) < 1 / 614889782588491410 ∧ (1 : ℝ) / 614889782588491410 < 17 / 10 * 10 ^ (-18 : ℤ) := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have := s120_crt_primes s120_primes15 s120_primes15_prime s120_primes15_inj
  rwa [s120_primorial15] at this
end CRT

section Unsat
/-- CLAIM 123(a), for every formula: a positive lower bound on a nonnegatively weighted energy over all Boolean vertices certifies UNSAT. -/
theorem s120_unsat_certificate {n m : ℕ} (F : Formula3 n m) (w : Fin m → ℝ) (hw : ∀ j, 0 ≤ w j) (LB : ℝ)
    (hLB : 0 < LB) (hcert : ∀ a : Fin n → Bool, LB ≤ ∑ j, w j * F.toSystem.clauseEnergy (spinOf a) j) :
    ¬ F.satisfiable := by
  rintro ⟨a, ha⟩
  have h0 : ∑ j, w j * F.toSystem.clauseEnergy (spinOf a) j = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [clauseEnergy_spinOf_eq_ite, if_pos (ha j), mul_zero]
  have := hcert a
  linarith

/-- completeness of that certificate: every unsatisfiable formula has one (weights 1, bound 1). -/
theorem s120_unsat_certificate_complete {n m : ℕ} (F : Formula3 n m) (h : ¬ F.satisfiable) :
    ∀ a : Fin n → Bool, 1 ≤ ∑ j, (1:ℝ) * F.toSystem.clauseEnergy (spinOf a) j := by
  intro a
  have : ¬ F.satBy a := fun hs => h ⟨a, hs⟩
  unfold Formula3.satBy at this
  push Not at this
  obtain ⟨j, hj⟩ := this
  have hnn : ∀ l, 0 ≤ (1:ℝ) * F.toSystem.clauseEnergy (spinOf a) l := fun l => by
    rw [clauseEnergy_spinOf_eq_ite]; split_ifs <;> norm_num
  calc (1:ℝ) = 1 * F.toSystem.clauseEnergy (spinOf a) j := by
        rw [clauseEnergy_spinOf_eq_ite, if_neg hj]; norm_num
    _ ≤ ∑ l, (1:ℝ) * F.toSystem.clauseEnergy (spinOf a) l :=
        Finset.single_le_sum (f := fun l => (1:ℝ) * F.toSystem.clauseEnergy (spinOf a) l) (fun l _ => hnn l)
          (Finset.mem_univ j)

/-- CLAIM 123(b), any number of equations and unknowns: a parity combination `0 = 1` refutes a GF(2) system. -/
theorem s120_gf2_certificate {R N : ℕ} (r : Fin R → Fin N → ZMod 2) (b : Fin R → ZMod 2) (c : Fin R → ZMod 2)
    (h0 : ∑ i, c i • r i = 0) (h1 : ∑ i, c i * b i = 1) :
    ¬ ∃ x : Fin N → ZMod 2, ∀ i, r i ⬝ᵥ x = b i := by
  rintro ⟨x, hx⟩
  have h2 : (∑ i, c i • r i) ⬝ᵥ x = ∑ i, c i * (r i ⬝ᵥ x) := by
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  rw [h0] at h2
  simp only [zero_dotProduct] at h2
  have h3 : ∑ i, c i * (r i ⬝ᵥ x) = ∑ i, c i * b i := Finset.sum_congr rfl fun i _ => by rw [hx i]
  have h4 : (1 : ZMod 2) = 0 := h1.symm.trans (h3.symm.trans h2.symm)
  exact absurd h4 (by decide)

/-- CLAIM 124: the number of independent parity rows never exceeds the number of variables. -/
theorem s120_independent_rows_le {N k : ℕ} (v : Fin k → Fin N → ZMod 2) (h : LinearIndependent (ZMod 2) v) :
    k ≤ N := by
  have := h.fintype_card_le_finrank
  simpa using this
end Unsat

section Nae
/-- a width-3 clause energy in its three coordinates. -/
def s120_cE (q₁ q₂ q₃ x₁ x₂ x₃ : ℝ) : ℝ := (1 - q₁ * x₁) / 2 * ((1 - q₂ * x₂) / 2) * ((1 - q₃ * x₃) / 2)

/-- first partial in `x₁`. -/
def s120_d1 (q₁ q₂ q₃ x₂ x₃ : ℝ) : ℝ := -(q₁ / 2) * ((1 - q₂ * x₂) / 2) * ((1 - q₃ * x₃) / 2)

/-- mixed partial `∂₂∂₁`. -/
def s120_d12 (q₁ q₂ q₃ x₃ : ℝ) : ℝ := (q₁ * q₂ / 4) * ((1 - q₃ * x₃) / 2)

theorem s120_d1_hasDeriv (q₁ q₂ q₃ x₁ x₂ x₃ : ℝ) :
    HasDerivAt (fun t => s120_cE q₁ q₂ q₃ t x₂ x₃) (s120_d1 q₁ q₂ q₃ x₂ x₃) x₁ := by
  have h := ((((hasDerivAt_const x₁ (1:ℝ)).sub ((hasDerivAt_id x₁).const_mul q₁)).div_const 2).mul_const
    ((1 - q₂ * x₂) / 2)).mul_const ((1 - q₃ * x₃) / 2)
  unfold s120_cE s120_d1
  convert h using 1
  simp; ring

theorem s120_d12_hasDeriv (q₁ q₂ q₃ x₂ x₃ : ℝ) :
    HasDerivAt (fun t => s120_d1 q₁ q₂ q₃ t x₃) (s120_d12 q₁ q₂ q₃ x₃) x₂ := by
  have h := (((((hasDerivAt_const x₂ (1:ℝ)).sub ((hasDerivAt_id x₂).const_mul q₂)).div_const 2).const_mul (-(q₁ / 2))).mul_const
    ((1 - q₃ * x₃) / 2))
  unfold s120_d1 s120_d12
  convert h using 1
  simp; ring

/-- CLAIM 129 with genuine partial derivatives: at the centroid, a clause and its antipodal partner have cancelling gradients
and constructively adding mixed Hessian entries `H₁₂ = q₁q₂/4 ≠ 0` (for every third polarity `q₃`). -/
theorem s120_antipodal_hessian_doubles (q₁ q₂ q₃ : ℝ) (hq1 : q₁ ≠ 0) (hq2 : q₂ ≠ 0) :
    HasDerivAt (fun t => s120_cE q₁ q₂ q₃ t 0 0) (-(q₁ / 8)) 0 ∧
    HasDerivAt (fun t => s120_cE (-q₁) (-q₂) (-q₃) t 0 0) (q₁ / 8) 0 ∧
    s120_d1 q₁ q₂ q₃ 0 0 + s120_d1 (-q₁) (-q₂) (-q₃) 0 0 = 0 ∧
    HasDerivAt (fun t => s120_d1 q₁ q₂ q₃ t 0) (q₁ * q₂ / 8) 0 ∧
    HasDerivAt (fun t => s120_d1 (-q₁) (-q₂) (-q₃) t 0) (q₁ * q₂ / 8) 0 ∧
    s120_d12 q₁ q₂ q₃ 0 + s120_d12 (-q₁) (-q₂) (-q₃) 0 = q₁ * q₂ / 4 ∧ q₁ * q₂ / 4 ≠ 0 := by
  have a1 := s120_d1_hasDeriv q₁ q₂ q₃ 0 0 0
  have a2 := s120_d1_hasDeriv (-q₁) (-q₂) (-q₃) 0 0 0
  have b1 := s120_d12_hasDeriv q₁ q₂ q₃ 0 0
  have b2 := s120_d12_hasDeriv (-q₁) (-q₂) (-q₃) 0 0
  unfold s120_d12 at b1 b2
  unfold s120_d1 at a1 a2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert a1 using 1; ring
  · convert a2 using 1; ring
  · unfold s120_d1; ring
  · convert b1 using 1; ring
  · convert b2 using 1; ring
  · unfold s120_d12; ring
  · exact div_ne_zero (mul_ne_zero hq1 hq2) (by norm_num)
end Nae

section Skew
/-- CLAIM 127, every odd dimension: a real skew-symmetric matrix of odd order is singular. -/
theorem s120_skew_det_odd {n : ℕ} (hn : Odd n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) : A.det = 0 := by
  have h1 : A.det = A.transpose.det := (Matrix.det_transpose A).symm
  rw [hA, Matrix.det_neg, Fintype.card_fin, hn.neg_one_pow] at h1
  linarith

/-- CLAIM 127, dimension 2: `det = w² ≥ 0`. -/
theorem s120_skew_det_two (w : ℝ) : (!![0, w; -w, 0] : Matrix (Fin 2) (Fin 2) ℝ).det = w ^ 2 := by
  rw [Matrix.det_fin_two_of]; ring

/-- CLAIM 127, dimension 4: `det = Pf² = (af − be + cd)² ≥ 0` for every skew-symmetric `4 × 4` block. -/
theorem s120_skew_det_four (a b c d e f : ℝ) :
    (!![0, a, b, c; -a, 0, d, e; -b, -d, 0, f; -c, -e, -f, 0] : Matrix (Fin 4) (Fin 4) ℝ).det
      = (a * f - b * e + c * d) ^ 2 := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring
end Skew

section Capacity
/-- thm16 for every number of factors: the dual-base logarithm of a product is the sum of the dual-base logarithms. -/
theorem s120_dualbase_log_prod {K : ℕ} (b c : ℝ) (hb : 1 < b) (hc : 1 < c) (p : Fin K → ℝ) (hp : ∀ i, 0 < p i) :
    Real.log c * (Real.log b / Real.log c) * Real.logb b (∏ i, p i)
      = ∑ i, Real.log c * (Real.log b / Real.log c) * Real.logb b (p i) := by
  have hlb : Real.log b ≠ 0 := (Real.log_pos hb).ne'
  have hlc : Real.log c ≠ 0 := (Real.log_pos hc).ne'
  have h : ∀ z, Real.log c * (Real.log b / Real.log c) * Real.logb b z = Real.log z := fun z => by
    unfold Real.logb; field_simp
  simp_rw [h]
  exact Real.log_prod (fun i _ => (hp i).ne')
end Capacity

end
