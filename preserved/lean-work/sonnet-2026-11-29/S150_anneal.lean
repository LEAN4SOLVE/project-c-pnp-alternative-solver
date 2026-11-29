section Anneal150

variable {M : ℕ}

/-- [Sonnet §150] the annealed soft-max with its `log_e M / β` offset removed: `(1/β) log_e` of the MEAN of `exp(β C_m)`. -/
def anneal150 (C : Fin M → ℝ) (β : ℝ) : ℝ := Real.log ((∑ m, Real.exp (β * C m)) / M) / β

theorem mean150_pos (hM : 0 < M) (C : Fin M → ℝ) (β : ℝ) : 0 < (∑ m, Real.exp (β * C m)) / M := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have : 0 < ∑ m, Real.exp (β * C m) := Finset.sum_pos (fun m _ => Real.exp_pos _) Finset.univ_nonempty
  positivity

/-- [Sonnet §150] LOWER ENDPOINT: the annealed soft-max is at least the arithmetic mean of the clause energies (Jensen). -/
theorem s150_mean_le (hM : 0 < M) (C : Fin M → ℝ) {β : ℝ} (hβ : 0 < β) :
    (∑ m, C m) / M ≤ anneal150 C β := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hconv := (convexOn_exp).map_sum_le (t := (Finset.univ : Finset (Fin M)))
    (w := fun _ => 1 / (M : ℝ)) (p := fun m => β * C m)
    (fun _ _ => by positivity) (by simp; field_simp) (fun _ _ => Set.mem_univ _)
  have h1 : Real.exp (β * ((∑ m, C m) / M)) ≤ (∑ m, Real.exp (β * C m)) / M := by
    have e1 : (∑ m : Fin M, (1 / (M : ℝ)) • (β * C m)) = β * ((∑ m, C m) / M) := by
      simp only [smul_eq_mul]
      rw [← Finset.mul_sum, ← Finset.mul_sum]; field_simp
    have e2 : (∑ m : Fin M, (1 / (M : ℝ)) • Real.exp (β * C m)) = (∑ m, Real.exp (β * C m)) / M := by
      simp only [smul_eq_mul]; rw [← Finset.mul_sum]; ring
    rw [e1, e2] at hconv
    exact hconv
  have h2 := Real.log_le_log (Real.exp_pos _) h1
  rw [Real.log_exp] at h2
  unfold anneal150
  rw [le_div_iff₀ hβ]; linarith

/-- [Sonnet §150] UPPER ENDPOINT: the annealed soft-max never exceeds the maximum energy. -/
theorem s150_le_max (hM : 0 < M) (C : Fin M → ℝ) {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK : ∀ m, C m ≤ K) :
    anneal150 C β ≤ K := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : (∑ m, Real.exp (β * C m)) / M ≤ Real.exp (β * K) := by
    rw [div_le_iff₀ hMr]
    calc (∑ m, Real.exp (β * C m)) ≤ ∑ _m : Fin M, Real.exp (β * K) :=
          Finset.sum_le_sum fun m _ => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hK m) hβ.le)
      _ = Real.exp (β * K) * M := by simp [mul_comm]
  have h2 := Real.log_le_log (mean150_pos hM C β) h1
  rw [Real.log_exp] at h2
  unfold anneal150
  rw [div_le_iff₀ hβ]; linarith

/-- [Sonnet §150] the annealed soft-max is within `log_e M / β` of ANY clause energy's value from below:
`C_{m0} - log_e M / β ≤ anneal`.  So the maximum is reached as `β → ∞`. -/
theorem s150_ge_each (hM : 0 < M) (C : Fin M → ℝ) {β : ℝ} (hβ : 0 < β) (m0 : Fin M) :
    C m0 - Real.log M / β ≤ anneal150 C β := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : Real.exp (β * C m0) / M ≤ (∑ m, Real.exp (β * C m)) / M := by
    apply div_le_div_of_nonneg_right _ hMr.le
    exact Finset.single_le_sum (f := fun m => Real.exp (β * C m)) (fun m _ => (Real.exp_pos _).le) (Finset.mem_univ m0)
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_div (Real.exp_pos _).ne' hMr.ne', Real.log_exp] at h2
  unfold anneal150
  rw [le_div_iff₀ hβ]
  have : (C m0 - Real.log M / β) * β = β * C m0 - Real.log M := by field_simp
  linarith

/-- [Sonnet §150] MONOTONE ANNEALING: raising `β` (equivalently the base `b = e^β`) never lowers the annealed potential, so
the potential rises from the MEAN (`β → 0+`) to the MAX (`β → ∞`) along the whole homotopy. -/
theorem s150_anneal_mono (hM : 0 < M) (C : Fin M → ℝ) {β₁ β₂ : ℝ} (h1 : 0 < β₁) (h12 : β₁ ≤ β₂) :
    anneal150 C β₁ ≤ anneal150 C β₂ := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have h2 : 0 < β₂ := lt_of_lt_of_le h1 h12
  set p : ℝ := β₂ / β₁ with hp
  have hp1 : 1 ≤ p := by rw [hp, le_div_iff₀ h1]; linarith
  have hpm := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin M))
    (fun _ => 1 / (M : ℝ)) (fun m => Real.exp (β₁ * C m))
    (fun _ _ => by positivity) (by simp; field_simp) (fun m _ => (Real.exp_pos _).le) hp1
  have e1 : (∑ m : Fin M, (1 / (M : ℝ)) * Real.exp (β₁ * C m)) = (∑ m, Real.exp (β₁ * C m)) / M := by
    rw [← Finset.mul_sum]; ring
  have e2 : (∑ m : Fin M, (1 / (M : ℝ)) * Real.exp (β₁ * C m) ^ p) = (∑ m, Real.exp (β₂ * C m)) / M := by
    rw [← Finset.mul_sum]
    have : ∀ m, Real.exp (β₁ * C m) ^ p = Real.exp (β₂ * C m) := by
      intro m; rw [← Real.exp_mul]; congr 1; rw [hp]; field_simp
    simp only [this]; ring
  rw [e1, e2] at hpm
  have h3 := Real.log_le_log (by have := mean150_pos hM C β₁; positivity) hpm
  rw [Real.log_rpow (mean150_pos hM C β₁)] at h3
  unfold anneal150
  rw [div_le_div_iff₀ h1 h2]
  have : β₂ * Real.log ((∑ m, Real.exp (β₁ * C m)) / M) = p * Real.log ((∑ m, Real.exp (β₁ * C m)) / M) * β₁ := by
    rw [hp]; field_simp
  nlinarith [h3, h1, this]

/-- [Sonnet §150] the project's soft-max potential `log_b (Σ b^{C_m})` is the annealed potential plus the offset `log_b M`. -/
theorem s150_logb_eq (hM : 0 < M) (C : Fin M → ℝ) {b : ℝ} (hb : 1 < b) :
    Real.logb b (∑ m, b ^ C m) = anneal150 C (Real.log b) + Real.logb b M := by
  have hb0 : 0 < b := by linarith
  have hβ : 0 < Real.log b := Real.log_pos hb
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hS : ∑ m, b ^ C m = ∑ m, Real.exp (Real.log b * C m) := Finset.sum_congr rfl fun m _ => Real.rpow_def_of_pos hb0 _
  have hpos : 0 < ∑ m, Real.exp (Real.log b * C m) := by
    have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    exact Finset.sum_pos (fun m _ => Real.exp_pos _) Finset.univ_nonempty
  unfold Real.logb anneal150
  rw [hS, Real.log_div hpos.ne' hMr.ne']
  field_simp
  ring

/-- [Sonnet §150] AT THE SHEET'S BASE `b = M^8` the annealed potential is within `1/8` of the maximum from below
(`β = 8 log_e M` gives `log_e M / β = 1/8`).  This is the exact content of "locks onto the max". -/
theorem s150_base_M8_locks_to_max_within_eighth (C : Fin M → ℝ) (hM2 : 2 ≤ M) (m0 : Fin M) :
    C m0 - 1 / 8 ≤ anneal150 C (Real.log ((M : ℝ) ^ 8)) := by
  have hM : 0 < M := by omega
  have hM1 : (1 : ℝ) < M := by exact_mod_cast hM2
  have hl : 0 < Real.log M := Real.log_pos hM1
  have he : Real.log ((M : ℝ) ^ 8) = 8 * Real.log M := by rw [Real.log_pow]; push_cast; ring
  have hβ : 0 < Real.log ((M : ℝ) ^ 8) := by rw [he]; positivity
  have h := s150_ge_each hM C hβ m0
  have : Real.log M / Real.log ((M : ℝ) ^ 8) = 1 / 8 := by rw [he]; field_simp
  linarith

end Anneal150
