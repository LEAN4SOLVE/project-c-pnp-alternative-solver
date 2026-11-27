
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
