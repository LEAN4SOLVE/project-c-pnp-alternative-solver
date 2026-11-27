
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
