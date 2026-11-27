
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
