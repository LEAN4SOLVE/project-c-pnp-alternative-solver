/-! # §120 part C: the L_infinity rounding horizon (claims 066, 105, 106, 107), prime-logarithm
independence and resonance (113-116), and GUE small-gap facts (118-120, 125) -/
section Rounding

/-- one clause with energy `< 1/8` has a literal with positive margin `q x > 0`. -/
theorem s120_clause_lt_eighth_has_pos {n m : ℕ} (F : Formula3 n m) (x : Fin n → ℝ) (j : Fin m)
    (h : F.toSystem.clauseEnergy x j < 1 / 8) : ∃ k : Fin 3, 0 < F.toSystem.q j k * x (F.toSystem.v j k) := by
  by_contra hno
  push Not at hno
  have hd : ∀ k : Fin 3, 1 / 2 ≤ literalDefect (F.toSystem.q j k) (x (F.toSystem.v j k)) := fun k => by
    unfold literalDefect; linarith [hno k]
  unfold ClauseSystem.clauseEnergy at h
  rw [Fin.prod_univ_three] at h
  have h1 := hd 0
  have h2 := hd 1
  have h3 := hd 2
  have : (1 / 2 : ℝ) * (1 / 2) * (1 / 2) ≤
      literalDefect (F.toSystem.q j 0) (x (F.toSystem.v j 0)) * literalDefect (F.toSystem.q j 1) (x (F.toSystem.v j 1)) *
        literalDefect (F.toSystem.q j 2) (x (F.toSystem.v j 2)) :=
    mul_le_mul (mul_le_mul h1 h2 (by norm_num) (by linarith)) h3 (by norm_num) (by positivity)
  linarith

/-- CLAIM 105 (the sufficient direction, for every number of variables `n` and clauses `m`): if every clause energy is below
`1/8` then sign-bit rounding satisfies the formula. -/
theorem s120_linf_sign_rounding {n m : ℕ} (F : Formula3 n m) (x : Fin n → ℝ)
    (h : ∀ j, F.toSystem.clauseEnergy x j < 1 / 8) : F.satBy (fun i => decide (0 < x i)) := by
  intro j
  obtain ⟨k, hk⟩ := s120_clause_lt_eighth_has_pos F x j (h j)
  refine ⟨k, ?_⟩
  unfold Formula3.toSystem at hk
  dsimp only at hk
  by_cases hs : (F j).2 k = true
  · rw [if_pos hs] at hk
    have : x ((F j).1 k) < 0 := by linarith
    simp [hs, this.not_gt]
  · have hs' : (F j).2 k = false := by simpa using hs
    rw [if_neg hs] at hk
    have : 0 < x ((F j).1 k) := by linarith
    simp [hs', this]

/-- CLAIM 105 with the maximum norm: `max_m C_m < 1/8` (independent of `M` and `N`). -/
theorem s120_linf_max_rounding {n m : ℕ} (F : Formula3 n m) (x : Fin n → ℝ) (Emax : ℝ)
    (hmax : ∀ j, F.toSystem.clauseEnergy x j ≤ Emax) (hE : Emax < 1 / 8) :
    F.satBy (fun i => decide (0 < x i)) :=
  s120_linf_sign_rounding F x fun j => lt_of_le_of_lt (hmax j) hE

theorem s120_energy_nonneg {n m : ℕ} (F : Formula3 n m) (x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ 1) (j : Fin m) :
    0 ≤ F.toSystem.clauseEnergy x j := by
  unfold ClauseSystem.clauseEnergy
  refine Finset.prod_nonneg fun k _ => ?_
  unfold literalDefect Formula3.toSystem
  dsimp only
  have h := abs_le.1 (hx ((F j).1 k))
  split_ifs <;> nlinarith [h.1, h.2]

/-- CLAIM 066: the `L1` condition `Σ C_m < 1/8` implies the `L∞` condition, hence rounding (inside the box). -/
theorem s120_l1_implies_linf {n m : ℕ} (F : Formula3 n m) (x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ 1)
    (h : F.toSystem.totalEnergy x < 1 / 8) : ∀ j, F.toSystem.clauseEnergy x j < 1 / 8 := by
  intro j
  have : F.toSystem.clauseEnergy x j ≤ F.toSystem.totalEnergy x :=
    Finset.single_le_sum (f := fun j => F.toSystem.clauseEnergy x j)
      (fun j _ => s120_energy_nonneg F x hx j) (Finset.mem_univ j)
  linarith

/-- the formula of CLAIM 106: `M` copies of the positive clause `(x0 ∨ x1 ∨ x2)`. -/
def s120_copies (M : ℕ) : Formula3 3 M := fun _ => (![0, 1, 2], ![false, false, false])

/-- the point of CLAIM 106: margins `+0.20, -0.80, -0.80`. -/
def s120_pt : Fin 3 → ℝ := ![1 / 5, -4 / 5, -4 / 5]

theorem s120_claim106_energy (M : ℕ) (j : Fin M) :
    (s120_copies M).toSystem.clauseEnergy s120_pt j = 81 / 250 := by
  simp [ClauseSystem.clauseEnergy, Formula3.toSystem, s120_copies, s120_pt, literalDefect, Fin.prod_univ_three]
  norm_num

/-- CLAIM 106, all `M`: sign rounding satisfies every clause although the `L1` energy is `81 M / 250`
(for `M = 2000`, `648`, far above `1/8`).  The arithmetic of the sheet: `0.40 · 0.81 = 0.324`; the sheet's
alternative figure `0.05` is a different number (`81/250 ≠ 1/20`), and `2000 · 0.05 = 100`. -/
theorem s120_claim106 (M : ℕ) :
    (s120_copies M).satBy (fun i => decide (0 < s120_pt i)) ∧
    (s120_copies M).toSystem.totalEnergy s120_pt = (M : ℝ) * (81 / 250) ∧
    (2000 : ℝ) * (81 / 250) = 648 ∧ (2000 : ℝ) * (1 / 20) = 100 ∧ (81 / 250 : ℝ) ≠ 1 / 20 ∧
    (2 / 5 : ℝ) * (9 / 10) ^ 2 = 81 / 250 := by
  refine ⟨fun j => ⟨0, ?_⟩, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · simp [s120_copies, s120_pt]
  · unfold ClauseSystem.totalEnergy
    simp [s120_claim106_energy]

/-- the wording "necessary and sufficient" of CLAIM 105 is only half right: the `L∞ < 1/8` condition is
SUFFICIENT (`s120_linf_sign_rounding`) but not necessary: here every clause has energy `81/250 ≥ 1/8` and rounding still
satisfies all clauses. -/
theorem s120_linf_not_necessary (M : ℕ) (hM : 0 < M) :
    ∃ (F : Formula3 3 M) (x : Fin 3 → ℝ), F.satBy (fun i => decide (0 < x i)) ∧
      ¬ (∀ j, F.toSystem.clauseEnergy x j < 1 / 8) := by
  refine ⟨s120_copies M, s120_pt, (s120_claim106 M).1, fun h => ?_⟩
  have := h ⟨0, hM⟩
  rw [s120_claim106_energy] at this
  norm_num at this

/-- the constant `1/8` cannot be enlarged: at the origin every clause has energy exactly `1/8` and no literal has positive margin. -/
theorem s120_eighth_sharp {n m : ℕ} (F : Formula3 n m) (j : Fin m) :
    F.toSystem.clauseEnergy (fun _ => 0) j = 1 / 8 ∧ ∀ k, ¬ 0 < F.toSystem.q j k * (0:ℝ) := by
  refine ⟨?_, fun k => by simp⟩
  unfold ClauseSystem.clauseEnergy literalDefect
  simp [Fin.prod_univ_three]
  norm_num
end Rounding

section Primes
open Finset

theorem s120_factorization_prod_pow {n : ℕ} (p : Fin n → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (a : Fin n → ℕ) (j : Fin n) :
    (∏ i, p i ^ a i).factorization (p j) = a j := by
  rw [Nat.factorization_prod (fun i _ => pow_ne_zero _ (hp i).ne_zero), Finset.sum_apply']
  simp_rw [(hp _).factorization_pow, Finsupp.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    have : p i ≠ p j := fun h => hi (hinj h)
    simp [this]
  · simp

/-- CLAIM 115 (natural exponents, every number `n` of distinct primes): `Σ a_i ln p_i = Σ d_i ln p_i → a = d`. -/
theorem s120_prime_nat_independence {n : ℕ} (p : Fin n → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (a d : Fin n → ℕ)
    (h : ∑ i, (a i : ℝ) * Real.log (p i) = ∑ i, (d i : ℝ) * Real.log (p i)) : a = d := by
  have hpos : ∀ i, (0:ℝ) < p i := fun i => by exact_mod_cast (hp i).pos
  have key : ∀ e : Fin n → ℕ, Real.log (∏ i, (p i : ℝ) ^ e i) = ∑ i, (e i : ℝ) * Real.log (p i) := by
    intro e
    rw [Real.log_prod (fun i _ => (pow_pos (hpos i) _).ne')]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.log_pow]
  have hlog : Real.log (∏ i, (p i : ℝ) ^ a i) = Real.log (∏ i, (p i : ℝ) ^ d i) := by
    rw [key, key, h]
  have hA : (0:ℝ) < ∏ i, (p i : ℝ) ^ a i := Finset.prod_pos fun i _ => pow_pos (hpos i) _
  have hD : (0:ℝ) < ∏ i, (p i : ℝ) ^ d i := Finset.prod_pos fun i _ => pow_pos (hpos i) _
  have hreal := Real.log_injOn_pos (Set.mem_Ioi.mpr hA) (Set.mem_Ioi.mpr hD) hlog
  have hnat : ∏ i, p i ^ a i = ∏ i, p i ^ d i := by exact_mod_cast hreal
  funext j
  have := congrArg (fun N => N.factorization (p j)) hnat
  simpa [s120_factorization_prod_pow p hp hinj] using this

/-- CLAIM 115 (integer vectors): `Σ k_i ln p_i = 0 → k = 0` for any number of distinct primes. -/
theorem s120_prime_log_independence {n : ℕ} (p : Fin n → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (k : Fin n → ℤ) (h : ∑ i, (k i : ℝ) * Real.log (p i) = 0) : k = 0 := by
  have hk : ∀ i, (k i : ℝ) = ((k i).toNat : ℝ) - ((-(k i)).toNat : ℝ) := fun i => by
    have := Int.toNat_sub_toNat_neg (k i)
    exact_mod_cast this.symm
  have h2 : ∑ i, ((k i).toNat : ℝ) * Real.log (p i) = ∑ i, ((-(k i)).toNat : ℝ) * Real.log (p i) := by
    have : ∑ i, (k i : ℝ) * Real.log (p i)
        = ∑ i, ((k i).toNat : ℝ) * Real.log (p i) - ∑ i, ((-(k i)).toNat : ℝ) * Real.log (p i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hk i]; ring
    linarith
  have := s120_prime_nat_independence p hp hinj _ _ h2
  funext i
  have hi := congrFun this i
  have := Int.toNat_sub_toNat_neg (k i)
  simp only [Pi.zero_apply]
  omega

/-- two primes, integer coefficients: `A ln p = B ln q` forces `A = B = 0` (no rational resonance). -/
theorem s120_two_primes_no_resonance (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (A B : ℤ)
    (h : (A : ℝ) * Real.log p = (B : ℝ) * Real.log q) : A = 0 ∧ B = 0 := by
  have hpq : Function.Injective (![p, q] : Fin 2 → ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have hpr : ∀ i, ((![p, q] : Fin 2 → ℕ) i).Prime := fun i => by fin_cases i <;> simpa
  have := s120_prime_log_independence (![p, q]) hpr hpq (![A, -B]) (by
    simp [Fin.sum_univ_two]; linarith)
  have h0 := congrFun this 0
  have h1 := congrFun this 1
  simp at h0 h1
  exact ⟨h0, h1⟩

/-- CLAIM 113: a rational frequency ratio (common period `P`) locks both oscillators into a closed loop. -/
theorem s120_rational_resonance_periodic (ωi ωj P : ℝ) (a b : ℤ) (hi : ωi * P = b * (2 * π))
    (hj : ωj * P = a * (2 * π)) (t : ℝ) :
    Real.cos (ωi * (t + P)) = Real.cos (ωi * t) ∧ Real.cos (ωj * (t + P)) = Real.cos (ωj * t) := by
  constructor
  · rw [mul_add, hi, Real.cos_add_int_mul_two_pi]
  · rw [mul_add, hj, Real.cos_add_int_mul_two_pi]

/-- CLAIM 116 (the elementary half): the frequencies `ln p`, `ln q` of two distinct primes have NO common period. -/
theorem s120_primes_no_common_period (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (P : ℝ) (hP : 0 < P)
    (a b : ℤ) (hi : Real.log p * P = b * (2 * π)) (hj : Real.log q * P = a * (2 * π)) : False := by
  have h1 : (a : ℝ) * Real.log p = (b : ℝ) * Real.log q := by
    have : ((a : ℝ) * Real.log p - (b : ℝ) * Real.log q) * P = 0 := by
      have e1 : (a : ℝ) * (Real.log p * P) = (a : ℝ) * (b * (2 * π)) := by rw [hi]
      have e2 : (b : ℝ) * (Real.log q * P) = (b : ℝ) * (a * (2 * π)) := by rw [hj]
      nlinarith [e1, e2]
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hP.ne'
  obtain ⟨ha, hb⟩ := s120_two_primes_no_resonance p q hp hq hne a b h1
  subst hb
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have h0 : Real.log p * P = 0 := by simpa using hi
  have := mul_pos hlp hP
  linarith
end Primes

section GUE
open Filter Topology

/-- CLAIM 119: `P_GUE(s)/s² → 32/π² > 0` as `s → 0`, and `P_GUE(0) = 0`. -/
theorem s120_gue_level_repulsion :
    Tendsto (fun s : ℝ => ((32 / π ^ 2) * s ^ 2 * Real.exp (-(4 / π) * s ^ 2)) / s ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (32 / π ^ 2)) ∧
    0 < 32 / π ^ 2 ∧ (32 / π ^ 2) * (0:ℝ) ^ 2 * Real.exp (-(4 / π) * (0:ℝ) ^ 2) = 0 := by
  refine ⟨?_, by positivity, by simp⟩
  have hc : Continuous fun s : ℝ => (32 / π ^ 2) * Real.exp (-(4 / π) * s ^ 2) := by fun_prop
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero, mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ 0 := hs
  field_simp

/-- CLAIM 118: the Poisson gap density `e^{-s}` has its maximum at `s = 0` (strictly decreasing for `s ≥ 0`). -/
theorem s120_poisson_max_at_zero (s : ℝ) (hs : 0 < s) : Real.exp (-s) < Real.exp (-0) := by
  apply Real.exp_lt_exp.2; linarith

/-- CLAIM 125: `∫₀^ε s² ds = ε³/3`, and the Poisson small-gap mass `∫₀^ε e^{-s} ds = 1 - e^{-ε}` is larger
(for `0 < ε < 1`): the quadratic GUE mass is smaller by the factor `ε²/3`. -/
theorem s120_gue_vs_poisson_mass (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    (∫ s in (0:ℝ)..ε, s ^ 2) = ε ^ 3 / 3 ∧ (∫ s in (0:ℝ)..ε, Real.exp (-s)) = 1 - Real.exp (-ε) ∧
    ε ^ 3 / 3 = (ε ^ 2 / 3) * ε ∧ ε ^ 3 / 3 < 1 - Real.exp (-ε) := by
  have hI : (∫ s in (0:ℝ)..ε, Real.exp (-s)) = 1 - Real.exp (-ε) := by
    have hd : ∀ x ∈ Set.uIcc (0:ℝ) ε, HasDerivAt (fun s => -Real.exp (-s)) (Real.exp (-x)) x := by
      intro x _
      have := ((hasDerivAt_neg x).exp).neg
      convert this using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 ε)]
    simp
    ring
  refine ⟨by simp [integral_pow]; ring, hI, by ring, ?_⟩
  have hex : 1 + ε ≤ Real.exp ε := by linarith [Real.add_one_le_exp ε]
  have hinv : Real.exp (-ε) ≤ 1 / (1 + ε) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) hex
  have h2 : ε / (1 + ε) ≤ 1 - Real.exp (-ε) := by
    have : 1 - 1 / (1 + ε) = ε / (1 + ε) := by field_simp; ring
    linarith
  have h3 : ε ^ 3 / 3 < ε / (1 + ε) := by
    rw [lt_div_iff₀ (by linarith)]
    nlinarith [mul_pos h0 h0, mul_pos (mul_pos h0 h0) h0]
  linarith

/-- CLAIM 120 (the elementary comparison): logarithmic number variance is below linear Poisson variance. -/
theorem s120_log_variance_lt_linear (L : ℝ) (hL : 0 < L) : (1 / π ^ 2) * Real.log L < L := by
  have hlog := Real.log_le_sub_one_of_pos hL
  have hpi : 3 < π := Real.pi_gt_three
  have hp2 : 9 < π ^ 2 := by nlinarith
  have hinv : 1 / π ^ 2 < 1 / 9 := one_div_lt_one_div_of_lt (by norm_num) hp2
  by_cases hneg : Real.log L ≤ 0
  · have : (1 / π ^ 2) * Real.log L ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
    linarith
  · push Not at hneg
    have : (1 / π ^ 2) * Real.log L ≤ (1 / 9) * Real.log L :=
      mul_le_mul_of_nonneg_right hinv.le hneg.le
    linarith
end GUE
