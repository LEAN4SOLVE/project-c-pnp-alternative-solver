/-- A pointwise sufficient soft threshold for the ordinary total-energy decoder. -/
theorem astra43_soft_total_threshold {M : ℕ} (hM : 0 < M) {b c : ℝ}
    (hb : 1 < b) (hc : 1 < c) (E : Fin M → ℝ)
    (hit : astraB_soft b c E < Real.logb b (M:ℝ) + 1 / (M:ℝ)) :
    ∑ i, E i < 1 := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hj := astraB_soft_mean_lower hM hb hc E (u := (∑ i, E i) / (M:ℝ))
    (by field_simp <;> ring)
  have h : (∑ i, E i) / (M:ℝ) < 1 / (M:ℝ) := by linarith
  exact (div_lt_div_iff_of_pos_right hm).mp h

/-- Equal clause energies 1/64 meet the repaired sign-decoding threshold at total energy one. -/
theorem astra43_repaired_soft_gap {c : ℝ} (hc : 1 < c) :
    (∑ _ : Fin 64, (1:ℝ)/64) = 1 ∧
    astraB_soft ((64:ℝ)^8) c (fun _ : Fin 64 => (1:ℝ)/64) <
      Real.logb ((64:ℝ)^8) 127 := by
  constructor
  · norm_num
  let z := ((64:ℝ)^8) ^ ((1:ℝ)/64)
  have hz : z ^ 64 = (64:ℝ)^8 := calc
    z ^ 64 = z ^ ((64:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
    _ = ((64:ℝ)^8) ^ (((1:ℝ)/64) * (64:ℝ)) := (Real.rpow_mul (by norm_num) _ _).symm
    _ = _ := by norm_num
  have hlt : z < 127 / 64 := by
    by_contra! hn
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 127/64) hn 64
    rw [hz] at h
    norm_num at h
  have hb : 1 < (64:ℝ)^8 := by norm_num
  rw [astraB_soft_eq hb hc]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  apply Real.logb_lt_logb hb
  · positivity
  · change 64 * z < 127
    linarith

/-- A cyclic coordinate sweep stays exactly at a point with zero slope on every axis. -/
theorem astra43_ordered_sweep_stationary {N M : ℕ} (S : ClauseSystem N M) (b : ℝ)
    (x : Fin N → ℝ) (stationary : ∀ i, bsetSoftSlope S b x i = 0) :
    ∀ k, softSweep S b x k = x := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < N <;> simp [softSweep, hk, ih, stationary, Function.update_eq_self]

