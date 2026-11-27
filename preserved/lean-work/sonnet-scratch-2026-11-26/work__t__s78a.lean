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
