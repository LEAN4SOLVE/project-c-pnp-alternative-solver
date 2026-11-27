import PCBase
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

/-- [Sonnet] B-048/B-071/B-072 (second difference of a log-sum-exp, every base `b > 1`, all `M > 0`):
    for exponents `c ± d` with `|d_m − d_n| ≤ ρ`, the symmetric second difference of
    `Φ = log_b Σ_m b^(·)` lies in `[0, (log_e b) ρ²/2]`.  Lower bound: convexity along the line.
    Upper bound: pairing the double sum `Z₊ Z₋` with `cosh` and `cosh y ≤ exp(y²/2)`. -/
theorem bset_lse_second_difference {M : ℕ} (hM : 0 < M) {b : ℝ} (hb : 1 < b)
    (c d : Fin M → ℝ) {ρ : ℝ} (hρ : ∀ m n, |d m - d n| ≤ ρ) :
    0 ≤ Real.logb b (∑ m, b ^ (c m + d m)) + Real.logb b (∑ m, b ^ (c m - d m))
          - 2 * Real.logb b (∑ m, b ^ c m) ∧
    Real.logb b (∑ m, b ^ (c m + d m)) + Real.logb b (∑ m, b ^ (c m - d m))
          - 2 * Real.logb b (∑ m, b ^ c m) ≤ Real.logb (Real.exp 1) b * ρ ^ 2 / 2 := by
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
  obtain ⟨h1, h2⟩ := bset_expsum_symm_core w y hw hK
  have e1 : ∑ m, b ^ (c m + d m) = ∑ m, w m * Real.exp (y m) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    show _ = Real.exp (L * c m) * Real.exp (L * d m)
    rw [Real.rpow_def_of_pos hb0, ← hLdef, ← Real.exp_add]; congr 1; ring
  have e2 : ∑ m, b ^ (c m - d m) = ∑ m, w m * Real.exp (-y m) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    show _ = Real.exp (L * c m) * Real.exp (-(L * d m))
    rw [Real.rpow_def_of_pos hb0, ← hLdef, ← Real.exp_add]; congr 1; ring
  have e3 : ∑ m, b ^ c m = ∑ m, w m := by
    refine Finset.sum_congr rfl fun m _ => ?_
    show _ = Real.exp (L * c m)
    rw [Real.rpow_def_of_pos hb0, ← hLdef]
  have hne : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hZ0 : 0 < ∑ m, w m := Finset.sum_pos (fun m _ => Real.exp_pos _) Finset.univ_nonempty
  have hZp : 0 < ∑ m, w m * Real.exp (y m) :=
    Finset.sum_pos (fun m _ => mul_pos (Real.exp_pos _) (Real.exp_pos _)) Finset.univ_nonempty
  have hZm : 0 < ∑ m, w m * Real.exp (-y m) :=
    Finset.sum_pos (fun m _ => mul_pos (Real.exp_pos _) (Real.exp_pos _)) Finset.univ_nonempty
  have hlog : ∀ X : ℝ, Real.logb b X = Real.log X / L := fun X => by rw [Real.logb, hLdef]
  have hlogE : Real.logb (Real.exp 1) b = L := by
    rw [Real.logb, Real.log_exp, div_one, hLdef]
  rw [e1, e2, e3, hlog, hlog, hlog, hlogE]
  have hP : Real.log ((∑ m, w m * Real.exp (y m)) * (∑ n, w n * Real.exp (-y n)))
      = Real.log (∑ m, w m * Real.exp (y m)) + Real.log (∑ m, w m * Real.exp (-y m)) :=
    Real.log_mul hZp.ne' hZm.ne'
  have hQ : Real.log ((∑ m, w m) ^ 2) = 2 * Real.log (∑ m, w m) := by
    rw [Real.log_pow]; norm_num
  have hlow : Real.log ((∑ m, w m) ^ 2) ≤
      Real.log ((∑ m, w m * Real.exp (y m)) * (∑ n, w n * Real.exp (-y n))) :=
    Real.log_le_log (by positivity) h1
  have hup : Real.log ((∑ m, w m * Real.exp (y m)) * (∑ n, w n * Real.exp (-y n))) ≤
      (L * ρ) ^ 2 / 2 + 2 * Real.log (∑ m, w m) := by
    have := Real.log_le_log (mul_pos hZp hZm) h2
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, hQ] at this
    exact this
  have eq : Real.log (∑ m, w m * Real.exp (y m)) / L + Real.log (∑ m, w m * Real.exp (-y m)) / L
      - 2 * (Real.log (∑ m, w m) / L) =
      (Real.log (∑ m, w m * Real.exp (y m)) + Real.log (∑ m, w m * Real.exp (-y m))
        - 2 * Real.log (∑ m, w m)) / L := by ring
  rw [eq]
  constructor
  · exact div_nonneg (by linarith) hL.le
  · rw [div_le_iff₀ hL]; nlinarith

/-- [Sonnet] the slope of a clause energy along any coordinate has size at most `1/2` on the box
    (all `N`, `M`; distinct variables, polarities `±1`): at most one of the three slots reads coordinate `i`,
    and that slot contributes `q/2` times a cofactor in `[0,1]`. -/
theorem bset_clause_slope_bound {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct) (hW : S.WellFormed)
    {x : Fin N → ℝ} (hx : ∀ i, InBox (x i)) (i : Fin N) (m : Fin M) :
    |∑ k : Fin 3, (if S.v m k = i then S.q m k / 2 * S.slotCofactor x m k else 0)| ≤ 1 / 2 := by
  have hterm : ∀ k : Fin 3,
      |(if S.v m k = i then S.q m k / 2 * S.slotCofactor x m k else 0)| ≤ 1 / 2 := by
    intro k
    split_ifs
    · obtain ⟨c0, c1⟩ := S.slotCofactor_mem_unit hW hx m k
      rw [abs_le]
      rcases hW m k with hq | hq <;> rw [hq] <;> constructor <;> nlinarith
    · simp
  have hne : ∀ a b : Fin 3, a ≠ b → S.v m a ≠ S.v m b := fun a b hab h => hab (hD m h)
  rw [Fin.sum_univ_three]
  by_cases a0 : S.v m 0 = i
  · have a1 : S.v m 1 ≠ i := fun e => hne 0 1 (by decide) (a0.trans e.symm)
    have a2 : S.v m 2 ≠ i := fun e => hne 0 2 (by decide) (a0.trans e.symm)
    rw [if_neg a1, if_neg a2, add_zero, add_zero]; exact hterm 0
  by_cases a1 : S.v m 1 = i
  · have a2 : S.v m 2 ≠ i := fun e => hne 1 2 (by decide) (a1.trans e.symm)
    rw [if_neg a0, if_neg a2, zero_add, add_zero]; exact hterm 1
  by_cases a2 : S.v m 2 = i
  · rw [if_neg a0, if_neg a1, zero_add, zero_add]; exact hterm 2
  · rw [if_neg a0, if_neg a1, if_neg a2]; simp

/-- [Sonnet] B-048 (per-AXIS Lipschitz constant `1/2`, every base `b > 1`, all `N`, `M`): moving ONE coordinate by
    `δ` changes every clause energy by at most `|δ|/2`, hence changes the soft-max potential by at most `|δ|/2`.
    The sheet's force bound `1/2` is therefore exactly right ALONG EACH AXIS (while the all-coordinate sup-norm
    constant is `3/2`, `softMax_potential_lipschitz_on_box`). -/
theorem bset_softmax_axis_lipschitz {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct) (hW : S.WellFormed)
    (hM : 0 < M) {b : ℝ} (hb : 1 < b) {x : Fin N → ℝ} (hx : ∀ i, InBox (x i)) (i : Fin N) (t : ℝ) :
    |Real.logb b (∑ m, b ^ S.clauseEnergy (Function.update x i t) m)
      - Real.logb b (∑ m, b ^ S.clauseEnergy x m)| ≤ |t - x i| / 2 := by
  refine softMax_lipschitz hM hb _ _ fun m => ?_
  rw [clauseEnergy_update_exact S hD x i t m]
  have hσ := bset_clause_slope_bound S hD hW hx i m
  have e : S.clauseEnergy x m - (t - x i) * (∑ k : Fin 3, (if S.v m k = i then S.q m k / 2 * S.slotCofactor x m k else 0))
      - S.clauseEnergy x m = -((t - x i) * (∑ k : Fin 3, (if S.v m k = i then S.q m k / 2 * S.slotCofactor x m k else 0))) := by ring
  rw [e, abs_neg, abs_mul]
  have := mul_le_mul_of_nonneg_left hσ (abs_nonneg (t - x i))
  linarith

/-- [Sonnet] Q-g / B-071 / B-072 — THE SOFT-MAX COORDINATE SECOND DIFFERENCE (every base `b > 1`, all `N`, `M > 0`;
    distinct variables, polarities `±1`, `x` in the box, ANY step `s`): with
    `Φ(t) = log_b Σ_m b^(C_m(x with x_i := t))`,
    `0 ≤ Φ(x_i + s) + Φ(x_i − s) − 2 Φ(x_i) ≤ (log_e b) · s² / 2`.
    So the potential is convex along every axis, with a curvature constant growing only like `log_e b`
    (= `8 log_e M` at `b = M^8`), in contrast to the Euclidean Hessian, which has no uniform bound. -/
theorem bset_softmax_coordinate_second_difference {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct)
    (hW : S.WellFormed) (hM : 0 < M) {b : ℝ} (hb : 1 < b) {x : Fin N → ℝ} (hx : ∀ i, InBox (x i))
    (i : Fin N) (s : ℝ) :
    0 ≤ Real.logb b (∑ m, b ^ S.clauseEnergy (Function.update x i (x i + s)) m)
        + Real.logb b (∑ m, b ^ S.clauseEnergy (Function.update x i (x i - s)) m)
        - 2 * Real.logb b (∑ m, b ^ S.clauseEnergy x m) ∧
    Real.logb b (∑ m, b ^ S.clauseEnergy (Function.update x i (x i + s)) m)
        + Real.logb b (∑ m, b ^ S.clauseEnergy (Function.update x i (x i - s)) m)
        - 2 * Real.logb b (∑ m, b ^ S.clauseEnergy x m) ≤ Real.logb (Real.exp 1) b * s ^ 2 / 2 := by
  set σ : Fin M → ℝ := fun m => ∑ k : Fin 3, (if S.v m k = i then S.q m k / 2 * S.slotCofactor x m k else 0)
    with hσdef
  have hσ : ∀ m, |σ m| ≤ 1 / 2 := fun m => bset_clause_slope_bound S hD hW hx i m
  have hp : ∀ m, S.clauseEnergy (Function.update x i (x i + s)) m = S.clauseEnergy x m + (-(s * σ m)) := by
    intro m; rw [clauseEnergy_update_exact S hD x i _ m]; simp only [hσdef]; ring
  have hq : ∀ m, S.clauseEnergy (Function.update x i (x i - s)) m = S.clauseEnergy x m - (-(s * σ m)) := by
    intro m; rw [clauseEnergy_update_exact S hD x i _ m]; simp only [hσdef]; ring
  have hρ : ∀ m n, |(-(s * σ m)) - (-(s * σ n))| ≤ |s| := by
    intro m n
    have : (-(s * σ m)) - (-(s * σ n)) = -(s * (σ m - σ n)) := by ring
    rw [this, abs_neg, abs_mul]
    have h1 : |σ m - σ n| ≤ 1 := by
      have := abs_sub (σ m) (σ n); linarith [hσ m, hσ n]
    nlinarith [abs_nonneg s, abs_nonneg (σ m - σ n)]
  have key := bset_lse_second_difference hM hb (fun m => S.clauseEnergy x m) (fun m => -(s * σ m)) hρ
  simp only [← hp, ← hq] at key
  rw [sq_abs] at key
  exact key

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

/-- [Sonnet] the slope of clause `m`'s energy along coordinate `i` (minus the clause's force term on `i`). -/
noncomputable def bsetAxisSlope {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ) (i : Fin N) (m : Fin M) : ℝ :=
  ∑ k : Fin 3, (if S.v m k = i then S.q m k / 2 * S.slotCofactor x m k else 0)

/-- [Sonnet] the soft-max potential's exact axis derivative: the `b^C`-weighted mean of the clause slopes. -/
noncomputable def bsetSoftSlope {N M : ℕ} (S : ClauseSystem N M) (b : ℝ) (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  -(∑ m, b ^ S.clauseEnergy x m * bsetAxisSlope S x i m) / ∑ m, b ^ S.clauseEnergy x m

/-- [Sonnet] Q-g / B-071 / B-072 — COORDINATE DESCENT LEMMA FOR THE SOFT-MAX POTENTIAL (every base `b > 1`, all `N`,
    `M > 0`, any step `s`; distinct variables, polarities `±1`, `x` in the box):
    `Φ(x_i + s) ≤ Φ(x) + s·g_i + (log_e b)·s²/2`, with `g_i = bsetSoftSlope` the exact axis derivative. -/
theorem bset_softmax_coordinate_descent {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct)
    (hW : S.WellFormed) (hM : 0 < M) {b : ℝ} (hb : 1 < b) {x : Fin N → ℝ} (hx : ∀ i, InBox (x i))
    (i : Fin N) (s : ℝ) :
    Real.logb b (∑ m, b ^ S.clauseEnergy (Function.update x i (x i + s)) m) ≤
      Real.logb b (∑ m, b ^ S.clauseEnergy x m) + s * bsetSoftSlope S b x i
        + Real.logb (Real.exp 1) b * s ^ 2 / 2 := by
  have hσ : ∀ m, |bsetAxisSlope S x i m| ≤ 1 / 2 := fun m => bset_clause_slope_bound S hD hW hx i m
  have hp : ∀ m, S.clauseEnergy (Function.update x i (x i + s)) m
      = S.clauseEnergy x m + (-(s * bsetAxisSlope S x i m)) := by
    intro m; rw [clauseEnergy_update_exact S hD x i _ m]; simp only [bsetAxisSlope]; ring
  have hρ : ∀ m n, |(-(s * bsetAxisSlope S x i m)) - (-(s * bsetAxisSlope S x i n))| ≤ |s| := by
    intro m n
    have : (-(s * bsetAxisSlope S x i m)) - (-(s * bsetAxisSlope S x i n))
        = -(s * (bsetAxisSlope S x i m - bsetAxisSlope S x i n)) := by ring
    rw [this, abs_neg, abs_mul]
    have h1 : |bsetAxisSlope S x i m - bsetAxisSlope S x i n| ≤ 1 := by
      have := abs_sub (bsetAxisSlope S x i m) (bsetAxisSlope S x i n); linarith [hσ m, hσ n]
    nlinarith [abs_nonneg s, abs_nonneg (bsetAxisSlope S x i m - bsetAxisSlope S x i n)]
  have key := bset_lse_descent hM hb (fun m => S.clauseEnergy x m)
    (fun m => -(s * bsetAxisSlope S x i m)) hρ
  simp only [← hp] at key
  rw [sq_abs] at key
  have e : (∑ m, b ^ S.clauseEnergy x m * -(s * bsetAxisSlope S x i m)) / ∑ m, b ^ S.clauseEnergy x m
      = s * bsetSoftSlope S b x i := by
    unfold bsetSoftSlope
    have h : ∑ m, b ^ S.clauseEnergy x m * -(s * bsetAxisSlope S x i m)
        = s * -(∑ m, b ^ S.clauseEnergy x m * bsetAxisSlope S x i m) := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [h, mul_div_assoc]
  rw [e] at key
  exact key

/-- [Sonnet] THE SOFT-MAX COORDINATE STEP DECREASES THE POTENTIAL (all `N`, `M > 0`, every `b > 1`): the step
    `s = −g_i / (log_e b)` along axis `i` lowers `Φ` by at least `g_i² / (2 log_e b)`
    (`= g_i² / (16 log_e M)` at `b = M^8`).  Hence the potential strictly decreases along any axis with `g_i ≠ 0`. -/
theorem bset_softmax_coordinate_step_decrease {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct)
    (hW : S.WellFormed) (hM : 0 < M) {b : ℝ} (hb : 1 < b) {x : Fin N → ℝ} (hx : ∀ i, InBox (x i))
    (i : Fin N) :
    Real.logb b (∑ m, b ^ S.clauseEnergy
        (Function.update x i (x i - bsetSoftSlope S b x i / Real.logb (Real.exp 1) b)) m) ≤
      Real.logb b (∑ m, b ^ S.clauseEnergy x m)
        - bsetSoftSlope S b x i ^ 2 / (2 * Real.logb (Real.exp 1) b) := by
  have hΛ : 0 < Real.logb (Real.exp 1) b := by
    rw [Real.logb, Real.log_exp, div_one]; exact Real.log_pos hb
  have h := bset_softmax_coordinate_descent S hD hW hM hb hx i (-(bsetSoftSlope S b x i / Real.logb (Real.exp 1) b))
  have e : x i + -(bsetSoftSlope S b x i / Real.logb (Real.exp 1) b)
      = x i - bsetSoftSlope S b x i / Real.logb (Real.exp 1) b := by ring
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  field_simp
  ring

/-- [Sonnet] at the sheet's base `b = M^8` (real `M ≥ 2`, natural number of clauses `M`): the curvature constant is
    `log_e b = 8 log_e M`, so the coordinate second difference is at most `4 s² log_e M`. -/
theorem bset_softmax_second_difference_pow8 {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct)
    (hW : S.WellFormed) (hM2 : 2 ≤ M) {x : Fin N → ℝ} (hx : ∀ i, InBox (x i)) (i : Fin N) (s : ℝ) :
    let b : ℝ := (M : ℝ) ^ 8
    Real.logb b (∑ m, b ^ S.clauseEnergy (Function.update x i (x i + s)) m)
        + Real.logb b (∑ m, b ^ S.clauseEnergy (Function.update x i (x i - s)) m)
        - 2 * Real.logb b (∑ m, b ^ S.clauseEnergy x m)
      ≤ 4 * Real.logb (Real.exp 1) (M : ℝ) * s ^ 2 := by
  intro b
  have hM2' : (2 : ℝ) ≤ M := by exact_mod_cast hM2
  have hb : 1 < b := by
    show 1 < (M : ℝ) ^ 8
    exact one_lt_pow₀ (by linarith) (by norm_num)
  have h := (bset_softmax_coordinate_second_difference S hD hW (by omega) hb hx i s).2
  have e : Real.logb (Real.exp 1) b = 8 * Real.logb (Real.exp 1) (M : ℝ) := by
    show Real.logb (Real.exp 1) ((M : ℝ) ^ 8) = _
    rw [Real.logb, Real.logb, Real.log_pow, Real.log_exp, div_one, div_one]; norm_num
  rw [e] at h
  linarith

/-- [Sonnet] B-071/B-072 (tangent lower bound = convexity, every base `b > 1`, all `M > 0`):
    `log_b Σ b^(c+d) ≥ log_b Σ b^c + (Σ b^c d)/(Σ b^c)` (Jensen for the exponential). -/
theorem bset_lse_tangent_lower {M : ℕ} (hM : 0 < M) {b : ℝ} (hb : 1 < b) (c d : Fin M → ℝ) :
    Real.logb b (∑ m, b ^ c m) + (∑ m, b ^ c m * d m) / (∑ m, b ^ c m)
      ≤ Real.logb b (∑ m, b ^ (c m + d m)) := by
  have hb0 : 0 < b := by linarith
  obtain ⟨L, hLdef⟩ : ∃ L, L = Real.log b := ⟨_, rfl⟩
  have hL : 0 < L := by rw [hLdef]; exact Real.log_pos hb
  let w : Fin M → ℝ := fun m => Real.exp (L * c m)
  let y : Fin M → ℝ := fun m => L * d m
  have hw : ∀ m, 0 ≤ w m := fun m => (Real.exp_pos _).le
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
  have hjen : Real.exp (L * μ) ≤ (∑ n, w n * Real.exp (y n)) / (∑ m, w m) := by
    have hcv := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun n => w n / (∑ m, w m))
      (p := fun n => y n) (fun n _ => div_nonneg (hw n) hW.le)
      (by rw [← Finset.sum_div]; exact div_self hW.ne') (fun _ _ => Set.mem_univ _)
    have e5 : ∑ n, (w n / ∑ m, w m) • (y n) = L * μ := by
      have h : ∀ n, (w n / ∑ m, w m) • (y n) = L * (w n * d n / ∑ m, w m) := fun n => by
        simp only [smul_eq_mul, y]; ring
      rw [Finset.sum_congr rfl (fun n _ => h n), ← Finset.mul_sum, ← Finset.sum_div]
    have e6 : ∑ n, (w n / ∑ m, w m) • Real.exp (y n) = (∑ n, w n * Real.exp (y n)) / (∑ m, w m) := by
      simp only [smul_eq_mul, div_mul_eq_mul_div, Finset.sum_div]
    rw [e5, e6] at hcv; exact hcv
  have hge : (∑ m, w m) * Real.exp (L * μ) ≤ ∑ n, w n * Real.exp (y n) := by
    rw [le_div_iff₀ hW] at hjen; linarith
  have hlog : ∀ X : ℝ, Real.logb b X = Real.log X / L := fun X => by rw [Real.logb, hLdef]
  have key : Real.log (∑ m, w m) + L * μ ≤ Real.log (∑ m, w m * Real.exp (y m)) := by
    have := Real.log_le_log (mul_pos hW (Real.exp_pos _)) hge
    rw [Real.log_mul hW.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    exact this
  rw [e1, e3, e4, hlog, hlog, ← hμ, le_div_iff₀ hL]
  have : (Real.log (∑ m, w m) / L + μ) * L = Real.log (∑ m, w m) + L * μ := by field_simp
  rw [this]; exact key

/-- [Sonnet] B-071/B-072 (the soft-max axis derivative, TWO-SIDED tangent bound; every `b > 1`, all `N`, `M > 0`):
    `0 ≤ Φ(x_i + s) − Φ(x) − s·g_i ≤ (log_e b)·s²/2`.  This identifies `g_i = bsetSoftSlope` as the exact
    derivative of the potential along axis `i` with an explicit two-sided error. -/
theorem bset_softmax_tangent_two_sided {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct)
    (hW : S.WellFormed) (hM : 0 < M) {b : ℝ} (hb : 1 < b) {x : Fin N → ℝ} (hx : ∀ i, InBox (x i))
    (i : Fin N) (s : ℝ) :
    0 ≤ Real.logb b (∑ m, b ^ S.clauseEnergy (Function.update x i (x i + s)) m)
        - Real.logb b (∑ m, b ^ S.clauseEnergy x m) - s * bsetSoftSlope S b x i ∧
    Real.logb b (∑ m, b ^ S.clauseEnergy (Function.update x i (x i + s)) m)
        - Real.logb b (∑ m, b ^ S.clauseEnergy x m) - s * bsetSoftSlope S b x i
      ≤ Real.logb (Real.exp 1) b * s ^ 2 / 2 := by
  have hp : ∀ m, S.clauseEnergy (Function.update x i (x i + s)) m
      = S.clauseEnergy x m + (-(s * bsetAxisSlope S x i m)) := by
    intro m; rw [clauseEnergy_update_exact S hD x i _ m]; simp only [bsetAxisSlope]; ring
  have e : (∑ m, b ^ S.clauseEnergy x m * -(s * bsetAxisSlope S x i m)) / ∑ m, b ^ S.clauseEnergy x m
      = s * bsetSoftSlope S b x i := by
    unfold bsetSoftSlope
    have h : ∑ m, b ^ S.clauseEnergy x m * -(s * bsetAxisSlope S x i m)
        = s * -(∑ m, b ^ S.clauseEnergy x m * bsetAxisSlope S x i m) := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [h, mul_div_assoc]
  have hlow := bset_lse_tangent_lower hM hb (fun m => S.clauseEnergy x m) (fun m => -(s * bsetAxisSlope S x i m))
  rw [e] at hlow
  simp only [← hp] at hlow
  have hup := bset_softmax_coordinate_descent S hD hW hM hb hx i s
  constructor <;> linarith
