
/-- [Sonnet] B-071/B-072 (descent form of the log-sum-exp bound, every base `b > 1`, all `M > 0`): for exponents
    `c + d` with `|d_m − d_n| ≤ ρ`,
    `log_b Σ b^(c+d) ≤ log_b Σ b^c + (Σ b^c d)/(Σ b^c) + (log_e b) ρ²/2`.
    The middle term is the exact first-order change (the soft-max derivative); the last is the curvature allowance. -/
theorem bset_lse_descent {M : ℕ} (hM : 0 < M) {b : ℝ} (hb : 1 < b)
    (c d : Fin M → ℝ) {ρ : ℝ} (hρ : ∀ m n, |d m - d n| ≤ ρ) :
    Real.logb b (∑ m, b ^ (c m + d m)) ≤ Real.logb b (∑ m, b ^ c m)
      + (∑ m, b ^ c m * d m) / (∑ m, b ^ c m) + Real.logb (Real.exp 1) b * ρ ^ 2 / 2 := by
  have hb0 : 0 < b := by linarith
  obtain ⟨L, hLdef⟩ : ∃ L, L = Real.log b := ⟨_, rfl⟩
  have hL : 0 < L := by rw [hLdef]; exact Real.log_pos hb
  let w : Fin M → ℝ := fun m => Real.exp (L * c m)
  let y : Fin M → ℝ := fun m => L * d m
  have hw : ∀ m, 0 ≤ w m := fun m => (Real.exp_pos _).le
  have hK : ∀ m n, |y m - y n| ≤ L * ρ := by
    intro m n
    show |L * d m - L * d n| ≤ L * ρ
    rw [← mul_sub, abs_mul, abs_of_pos hL]
    exact mul_le_mul_of_nonneg_left (hρ m n) hL.le
  obtain ⟨-, h2⟩ := bset_expsum_symm_core w y hw hK
  have hbw : ∀ m, b ^ c m = w m := fun m => by
    show _ = Real.exp (L * c m)
    rw [Real.rpow_def_of_pos hb0, ← hLdef]
  have e1 : ∑ m, b ^ (c m + d m) = ∑ m, w m * Real.exp (y m) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    show _ = Real.exp (L * c m) * Real.exp (L * d m)
    rw [Real.rpow_def_of_pos hb0, ← hLdef, ← Real.exp_add]; congr 1; ring
  have e3 : ∑ m, b ^ c m = ∑ m, w m := Finset.sum_congr rfl fun m _ => hbw m
  have e4 : ∑ m, b ^ c m * d m = ∑ m, w m * d m := Finset.sum_congr rfl fun m _ => by rw [hbw]
  have hne : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hW : 0 < ∑ m, w m := Finset.sum_pos (fun m _ => Real.exp_pos _) Finset.univ_nonempty
  have hZp : 0 < ∑ m, w m * Real.exp (y m) :=
    Finset.sum_pos (fun m _ => mul_pos (Real.exp_pos _) (Real.exp_pos _)) Finset.univ_nonempty
  set μ : ℝ := (∑ m, w m * d m) / (∑ m, w m) with hμ
  -- Jensen: exp(-L μ) ≤ Z₋ / W
  have hjen : Real.exp (-(L * μ)) ≤ (∑ n, w n * Real.exp (-y n)) / (∑ m, w m) := by
    have hcv := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun n => w n / (∑ m, w m))
      (p := fun n => -y n) (fun n _ => div_nonneg (hw n) hW.le)
      (by rw [← Finset.sum_div]; exact div_self hW.ne') (fun _ _ => Set.mem_univ _)
    have e5 : ∑ n, (w n / ∑ m, w m) • (-y n) = -(L * μ) := by
      have h : ∀ n, (w n / ∑ m, w m) • (-y n) = -(L * (w n * d n / ∑ m, w m)) := fun n => by
        simp only [smul_eq_mul, y]; ring
      rw [Finset.sum_congr rfl (fun n _ => h n), Finset.sum_neg_distrib, ← Finset.mul_sum,
        ← Finset.sum_div]
    have e6 : ∑ n, (w n / ∑ m, w m) • Real.exp (-y n) = (∑ n, w n * Real.exp (-y n)) / (∑ m, w m) := by
      simp only [smul_eq_mul, div_mul_eq_mul_div, Finset.sum_div]
    rw [e5, e6] at hcv; exact hcv
  have hZm_ge : (∑ m, w m) * Real.exp (-(L * μ)) ≤ ∑ n, w n * Real.exp (-y n) := by
    rw [le_div_iff₀ hW] at hjen; linarith
  have h3 : (∑ m, w m * Real.exp (y m)) * ((∑ m, w m) * Real.exp (-(L * μ)))
      ≤ Real.exp ((L * ρ) ^ 2 / 2) * (∑ m, w m) ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_left hZm_ge hZp.le) h2
  have hE : 0 < Real.exp (L * μ) := Real.exp_pos _
  have h4 : ∑ m, w m * Real.exp (y m) ≤ Real.exp ((L * ρ) ^ 2 / 2) * (∑ m, w m) * Real.exp (L * μ) := by
    have h5 : (∑ m, w m * Real.exp (y m)) * (∑ m, w m) ≤
        (Real.exp ((L * ρ) ^ 2 / 2) * (∑ m, w m) * Real.exp (L * μ)) * (∑ m, w m) := by
      have : (∑ m, w m * Real.exp (y m)) * (∑ m, w m) =
          ((∑ m, w m * Real.exp (y m)) * ((∑ m, w m) * Real.exp (-(L * μ)))) * Real.exp (L * μ) := by
        rw [Real.exp_neg]; field_simp
      rw [this]
      calc _ ≤ (Real.exp ((L * ρ) ^ 2 / 2) * (∑ m, w m) ^ 2) * Real.exp (L * μ) :=
            mul_le_mul_of_nonneg_right h3 hE.le
        _ = _ := by ring
    exact le_of_mul_le_mul_right h5 hW
  have hlog : ∀ X : ℝ, Real.logb b X = Real.log X / L := fun X => by rw [Real.logb, hLdef]
  have hlogE : Real.logb (Real.exp 1) b = L := by
    rw [Real.logb, Real.log_exp, div_one, hLdef]
  have key : Real.log (∑ m, w m * Real.exp (y m)) ≤
      Real.log (∑ m, w m) + L * μ + (L * ρ) ^ 2 / 2 := by
    have := Real.log_le_log hZp h4
    rw [Real.log_mul (by positivity) hE.ne', Real.log_mul (Real.exp_pos _).ne' hW.ne', Real.log_exp,
      Real.log_exp] at this
    linarith
  rw [e1, e3, e4, hlog, hlog, hlogE, div_le_iff₀ hL]
  have : (Real.log (∑ m, w m) / L + (∑ m, w m * d m) / (∑ m, w m) + L * ρ ^ 2 / 2) * L =
      Real.log (∑ m, w m) + L * μ + (L * ρ) ^ 2 / 2 := by
    rw [hμ]; field_simp
  rw [this]; exact key
