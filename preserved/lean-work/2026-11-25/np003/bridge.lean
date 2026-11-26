/-- Coordinate derivative of the actual fixed-weight energy, at every real input. -/
theorem np003_energy_axis {N M : ℕ} (S : ClauseSystem N M) (h : S.Distinct)
    (a : Fin M → ℝ) (x : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    HasDerivAt (fun u => S.wEnergy a (Function.update x i u)) (wGrad S a x i) t := by
  simp_rw [wEnergy_update_exact S h a x i]
  rw [wGrad_eq_neg_force S h]
  convert (hasDerivAt_const t (S.wEnergy a x)).sub
    (((hasDerivAt_id t).sub_const (x i)).mul_const (S.force a x i)) using 1 <;> simp <;> funext u <;> rfl

/-- The entry (i,j) differentiates the i-th coordinate derivative in coordinate j. -/
def np003Hessian {N M : ℕ} (S : ClauseSystem N M) (a : Fin M → ℝ)
    (x : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => deriv (fun u => wGrad S a (Function.update x j u) i) (x j)

theorem np003_hessian_diag {N M : ℕ} (S : ClauseSystem N M) (a : Fin M → ℝ)
    (x : Fin N → ℝ) (i : Fin N) : np003Hessian S a x i i = 0 := by
  simp [np003Hessian, wGrad_update_self]

theorem np003_hessian_offdiag {N M : ℕ} (S : ClauseSystem N M) (h : S.Distinct)
    (a : Fin M → ℝ) (x : Fin N → ℝ) {i j : Fin N} (hne : j ≠ i) :
    np003Hessian S a x i j = wMixed' S a x i j := by
  unfold np003Hessian
  simp_rw [wGrad_update_exact S h a x hne]
  have d := (hasDerivAt_const (x j) (wGrad S a x i)).add
    (((hasDerivAt_id (x j)).sub_const (x j)).mul_const (wMixed' S a x i j))
  simpa using d.deriv

theorem np003_hessian_symmetric {N M : ℕ} (S : ClauseSystem N M) (h : S.Distinct)
    (a : Fin M → ℝ) (x : Fin N → ℝ) (i j : Fin N) :
    np003Hessian S a x j i = np003Hessian S a x i j := by
  by_cases he : i = j
  · subst j; rfl
  rw [np003_hessian_offdiag S h a x he, np003_hessian_offdiag S h a x (Ne.symm he)]
  unfold wMixed' wGrad
  simp_rw [Function.update_comm he]
  ring

theorem np003_actual_hessian_not_psd {N M : ℕ} (S : ClauseSystem N M) (h : S.Distinct)
    (a : Fin M → ℝ) (x : Fin N → ℝ) (i j : Fin N) (hn : np003Hessian S a x i j ≠ 0) :
    ¬ (np003Hessian S a x).PosSemidef :=
  np003_hessian_not_psd _ i j (np003_hessian_diag S a x) (np003_hessian_symmetric S h a x i j) hn

/-- Holding all complementary coordinates fixed gives the same pure second partial
on free axes. The sum on an arbitrary (also empty) free face is zero. -/
theorem np003_face_laplacian {N M : ℕ} (S : ClauseSystem N M) (a : Fin M → ℝ)
    (x : Fin N → ℝ) (free : Finset (Fin N)) :
    ∑ i ∈ free, np003Hessian S a x i i = 0 := by simp [np003_hessian_diag]

/-- On this concrete SAT input the true gradient and the whole Hessian vanish
at the origin, above the rounding threshold. -/
theorem np003_flat_satisfiable :
    astraB_doubleParity.satisfiable ∧
    astraB_doubleParity.toSystem.totalEnergy (fun _ => 0) = 1 ∧
    (∀ i : Fin 3, wGrad astraB_doubleParity.toSystem (fun _ => 1) (fun _ => 0) i = 0) ∧
    np003Hessian astraB_doubleParity.toSystem (fun _ => 1) (fun _ => 0) = 0 := by
  have unit : ∀ x, astraB_doubleParity.toSystem.wEnergy (fun _ => 1) x = 1-x 0*x 1*x 2 := by
    intro x
    simpa [ClauseSystem.wEnergy, ClauseSystem.totalEnergy] using astraB_doubleParity_energy x
  refine ⟨astraB_doubleParity_sat, by simp [astraB_doubleParity_energy], ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [wGrad, unit, Function.update]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [np003Hessian, wGrad, unit, Function.update]

/-- Any distribution supported on the vertices of a three-coordinate face
at the all-false guard corner strictly increases energy if it leaves the corner
with positive probability. No product-independence assumption is necessary. -/
theorem np003_guard_face (w : Fin 32 → ℝ) (hw : ∀ m, 0 ≤ w m) (hs : ∑ m, w m = 1)
    (hsupp : ∀ m, 3 < astra43ChangedBits m.val → w m = 0) :
    1 + 2 * (∑ m, if 0 < astra43ChangedBits m.val then w m else 0)
      ≤ ∑ m, w m * (astra43GuardViolations m.val : ℝ) := by
  have step (m : Fin 32) :
      w m + 2*(if 0 < astra43ChangedBits m.val then w m else 0)
        ≤ w m * (astra43GuardViolations m.val : ℝ) := by
    by_cases h3 : astra43ChangedBits m.val ≤ 3
    · by_cases hz : 0 < astra43ChangedBits m.val
      · rw [if_pos hz]
        have hb : (3 : ℝ) ≤ astra43GuardViolations m.val := by
          exact_mod_cast astra43_guard_strict_neighbors m hz h3
        nlinarith [mul_nonneg (hw m) (sub_nonneg.mpr hb)]
      · rw [if_neg hz]
        have hb : (1 : ℝ) ≤ astra43GuardViolations m.val := by exact_mod_cast astra43_guard_three_flip_barrier m h3
        nlinarith [mul_nonneg (hw m) (sub_nonneg.mpr hb)]
    · simp [hsupp m (lt_of_not_ge h3)]
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, hs] using
    (Finset.sum_le_sum (s := Finset.univ) (fun m _ => step m))

/-- The witness-only stopping condition never accepts a candidate for the full cube. -/
theorem np003_no_witness_stop (candidate : ℕ → Fin 3 → Bool) :
    ¬ ∃ t, evalConcreteFormula3 cube8 (candidate t) = true := by
  rintro ⟨t, ht⟩
  exact cube8_unsatisfiable ⟨candidate t, ht⟩

theorem np003_no_constant_decider (v : Bool) :
    ¬ (∀ F : List (ConcreteClause3 3), v = true ↔ IsSatisfiable3 F) := by
  intro h
  have hv : v = true := (h []).2 ⟨fun _ => false, rfl⟩
  exact cube8_unsatisfiable ((h cube8).1 hv)

/-- The quantified predicate must include correctness as well as runtime. -/
theorem np003_quantifier_negation {P X : Type*} (good : P → ℕ → X → Prop) :
    (¬ ∀ p k, ∃ x, ¬ good p k x) ↔ ∃ p k, ∀ x, good p k x := by
  classical
  simp only [Classical.not_forall, not_exists, Classical.not_not]

/-- A four-way conditioning bound for two untouched coordinates. All energy
values are nonnegative; with both untouched coordinates false the guard costs ≥ 1. -/
theorem np003_guard_two_untouched (p A B C D : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (ha : 1 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D) :
    (1-p)^2 ≤ (1-p)^2*A + p*(1-p)*B + (1-p)*p*C + p^2*D := by
  have hp : 0 ≤ 1-p := by linarith
  nlinarith [mul_nonneg (sq_nonneg (1-p)) (sub_nonneg.mpr ha),
    mul_nonneg (mul_nonneg h0 hp) hb, mul_nonneg (mul_nonneg hp h0) hc,
    mul_nonneg (sq_nonneg p) hd]

/-- For any fixed finite candidate budget, choose an interior start close enough
to the guard corner that all candidate reductions together fall short of its energy. -/
theorem np003_guard_no_uniform_aggregate (L : ℕ) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1/4 ∧
      ∀ after : Fin L → ℝ, (∀ i, (1-p)^2 ≤ after i) →
      ∑ i, ((1-p)^3 + 30*p*(1-p)^2 - after i) < (1-p)^3 + 30*p*(1-p)^2 := by
  let p : ℝ := 1 / (100*((L : ℝ)+1))
  have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have hden : 0 < 100*((L:ℝ)+1) := by linarith
  have hpos : 0 < p := one_div_pos.mpr hden
  have hsmall : p ≤ 1/4 := by
    dsimp [p]; apply (div_le_iff₀ hden).2; linarith
  have hprod : p*(100*((L:ℝ)+1)) = 1 := by dsimp [p]; field_simp
  refine ⟨p,hpos,hsmall,?_⟩
  intro after ha
  have ub := np003_guard_sum_budget L p after ha
  have hfac : (1-p)^2 ≤ 1 := by nlinarith [mul_nonneg hpos.le (show 0 ≤ 2-p by linarith)]
  have hrate : (L:ℝ)*29*p < 1 := by nlinarith
  have hnon : 0 ≤ (L:ℝ)*29*p := by positivity
  exact lt_trans (lt_of_le_of_lt (ub.trans (by simpa using mul_le_mul_of_nonneg_left hfac hnon)) hrate)
    (astra43_guard_diagonal_above_one p hpos hsmall)

/-- Two disjoint copies give exactly nine pinned spins among ten active spins.
Start block A on mask 0. In block B pin four true and mix masks 15 and 31.
Every feasible change of at most three coordinates has the displayed bound;
the second block may even be replaced by an arbitrary probability distribution. -/
theorem np003_nine_pinned_barrier (p : ℝ) (w u : Fin 32 → ℝ)
    (hw : ∀ m, 0 ≤ w m) (hu : ∀ m, 0 ≤ u m) (hs : ∑ m, w m = 1)
    (hsupp : ∀ m, 3 < astra43ChangedBits m.val → w m = 0) :
    (astra43GuardViolations 0 : ℝ) + (1-p)*(astra43GuardViolations 15 : ℝ) +
      p*(astra43GuardViolations 31 : ℝ) ≤
      ∑ m, w m*(astra43GuardViolations m.val : ℝ) +
      ∑ m, u m*(astra43GuardViolations m.val : ℝ) := by
  obtain ⟨h0,h31,h15⟩ := astra43_guard_endpoints
  rw [h0,h15,h31]
  have hf := np003_guard_face w hw hs hsupp
  have hdist : 0 ≤ ∑ m : Fin 32, if 0 < astra43ChangedBits m.val then w m else 0 :=
    Finset.sum_nonneg (fun m _ => by split <;> first | exact hw m | exact le_rfl)
  have hsecond : 0 ≤ ∑ m, u m*(astra43GuardViolations m.val : ℝ) :=
    Finset.sum_nonneg (fun m _ => mul_nonneg (hu m) (Nat.cast_nonneg _))
  push_cast
  linarith

/-- On any coordinate line, the radial term outside that coordinate is constant.
The best of the two realizable antipodal steps lowers the shifted potential by
at least lam*s²/2 whenever lam>0 and s is nonzero. -/
theorem np003_shifted_axis_escape {N M : ℕ} (S : ClauseSystem N M) (h : S.Distinct)
    (a : Fin M → ℝ) (x : Fin N → ℝ) (i : Fin N) (s lam : ℝ) :
    let U := fun t => S.wEnergy a (Function.update x i t) - lam/2 *
      ((∑ j ∈ Finset.univ.erase i, (x j)^2) + t^2)
    min (U (x i + s)) (U (x i - s)) ≤ U (x i) - lam/2*s^2 := by
  dsimp only
  simp_rw [wEnergy_update_exact S h a x i]
  rcases le_total ((S.force a x i + lam * x i)*s) 0 with hs | hs
  · exact (min_le_right _ _).trans (by nlinarith)
  · exact (min_le_left _ _).trans (by nlinarith)

/-- The radial shift subtracts lam on each pure second partial. -/
theorem np003_actual_shifted_eigenvalue {N M : ℕ} (hn : 0 < N)
    (S : ClauseSystem N M) (h : S.Distinct) (a : Fin M → ℝ) (x : Fin N → ℝ) (lam : ℝ) :
    let A := np003Hessian S a x - Matrix.diagonal (fun _ => lam)
    ∃ hA : A.IsHermitian, ∃ i, hA.eigenvalues i ≤ -lam := by
  dsimp only
  let A := np003Hessian S a x - Matrix.diagonal (fun _ => lam)
  have hs : A.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    by_cases eq : i = j
    · subst j; simp [A]
    · simp [A, Matrix.diagonal_apply_ne, eq, Ne.symm eq, np003_hessian_symmetric S h a x i j]
  refine ⟨hs, np003_shifted_eigenvalue hn A hs lam ?_⟩
  simp [A, np003_trace _ (np003_hessian_diag S a x), Matrix.trace_diagonal, neg_mul]

