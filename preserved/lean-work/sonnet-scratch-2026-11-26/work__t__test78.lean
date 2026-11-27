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
