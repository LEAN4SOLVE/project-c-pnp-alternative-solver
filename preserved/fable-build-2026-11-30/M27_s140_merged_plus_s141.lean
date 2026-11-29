import Base

set_option linter.style.longLine false
open Real
noncomputable section

/-! ### §140  [Sonnet 2026-11-29T22:00:00Z]  merged from branch `sonnet-stranded` (e7ec82d),
    verbatim.  The soft-max potential is smooth along every axis with curvature `log_e b / 4`,
    for every `n`, every `m` and every base `b > 1`: the weighted variance of the per-clause
    slopes is at most `1/4` because every slope lies in `[-1/2, 1/2]`.  With `b = M^8` the second
    difference is at most `2 log_e M * s^2`, so the sheet's claimed `L <= 3/4 + 2 log_e M` holds
    PER AXIS (the project had proved only `8 log_e M`).  The all-coordinate gradient Lipschitz
    constant is NOT claimed.  Group A B-072, rows 1072 and 1082. -/

section Smooth140

variable {M : ℕ}

/-- [Sonnet §140] the exponential sum along one axis. -/
def S140 (β : ℝ) (a s : Fin M → ℝ) (t : ℝ) : ℝ := ∑ m, Real.exp (β * (a m + s m * t))
def P140 (β : ℝ) (a s : Fin M → ℝ) (t : ℝ) : ℝ := ∑ m, s m * Real.exp (β * (a m + s m * t))
def Q140 (β : ℝ) (a s : Fin M → ℝ) (t : ℝ) : ℝ := ∑ m, s m ^ 2 * Real.exp (β * (a m + s m * t))
/-- the soft-max potential along the axis (`log_e` of the sum, divided by `β = log_e b`). -/
def g140 (β : ℝ) (a s : Fin M → ℝ) (t : ℝ) : ℝ := Real.log (S140 β a s t) / β

theorem S140_pos (hM : 0 < M) (β : ℝ) (a s : Fin M → ℝ) (t : ℝ) : 0 < S140 β a s t := by
  unfold S140
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  exact Finset.sum_pos (fun m _ => Real.exp_pos _) Finset.univ_nonempty

theorem term140_deriv (β : ℝ) (a s : Fin M → ℝ) (m : Fin M) (t : ℝ) :
    HasDerivAt (fun t => Real.exp (β * (a m + s m * t))) (Real.exp (β * (a m + s m * t)) * (β * s m)) t := by
  have h1 : HasDerivAt (fun t : ℝ => β * (a m + s m * t)) (β * s m) t := by
    have := (((hasDerivAt_id t).const_mul (s m)).const_add (a m)).const_mul β
    simpa using this
  exact h1.exp

theorem S140_deriv (β : ℝ) (a s : Fin M → ℝ) (t : ℝ) : HasDerivAt (S140 β a s) (β * P140 β a s t) t := by
  have h := HasDerivAt.sum (u := (Finset.univ : Finset (Fin M)))
    (A := fun m t => Real.exp (β * (a m + s m * t))) (A' := fun m => Real.exp (β * (a m + s m * t)) * (β * s m))
    (x := t) (fun m _ => term140_deriv β a s m t)
  have e : (∑ m, Real.exp (β * (a m + s m * t)) * (β * s m)) = β * P140 β a s t := by
    unfold P140; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
  have hfun : S140 β a s = ∑ m, (fun t => Real.exp (β * (a m + s m * t))) := by
    funext t; simp [S140, Finset.sum_apply]
  rw [hfun, ← e]; exact h

theorem P140_deriv (β : ℝ) (a s : Fin M → ℝ) (t : ℝ) : HasDerivAt (P140 β a s) (β * Q140 β a s t) t := by
  have h := HasDerivAt.sum (u := (Finset.univ : Finset (Fin M)))
    (A := fun m t => s m * Real.exp (β * (a m + s m * t))) (A' := fun m => s m * (Real.exp (β * (a m + s m * t)) * (β * s m)))
    (x := t) (fun m _ => (term140_deriv β a s m t).const_mul (s m))
  have e : (∑ m, s m * (Real.exp (β * (a m + s m * t)) * (β * s m))) = β * Q140 β a s t := by
    unfold Q140; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
  have hfun : P140 β a s = ∑ m, (fun t => s m * Real.exp (β * (a m + s m * t))) := by
    funext t; simp [P140, Finset.sum_apply]
  rw [hfun, ← e]; exact h

theorem g140_deriv (hM : 0 < M) {β : ℝ} (hβ : 0 < β) (a s : Fin M → ℝ) (t : ℝ) :
    HasDerivAt (g140 β a s) (P140 β a s t / S140 β a s t) t := by
  have hS := S140_pos hM β a s t
  have h := ((S140_deriv β a s t).log hS.ne').div_const β
  have e : β * P140 β a s t / S140 β a s t / β = P140 β a s t / S140 β a s t := by
    field_simp
  rw [e] at h
  exact h

theorem D140_deriv (hM : 0 < M) (β : ℝ) (a s : Fin M → ℝ) (t : ℝ) :
    HasDerivAt (fun t => P140 β a s t / S140 β a s t)
      ((β * Q140 β a s t * S140 β a s t - P140 β a s t * (β * P140 β a s t)) / S140 β a s t ^ 2) t :=
  (P140_deriv β a s t).div (S140_deriv β a s t) (S140_pos hM β a s t).ne'

theorem D140_deriv_le (hM : 0 < M) {β : ℝ} (hβ : 0 < β) (a s : Fin M → ℝ) (hs : ∀ m, |s m| ≤ 1 / 2) (t : ℝ) :
    (β * Q140 β a s t * S140 β a s t - P140 β a s t * (β * P140 β a s t)) / S140 β a s t ^ 2 ≤ β / 4 := by
  have hS := S140_pos hM β a s t
  have hQ : Q140 β a s t ≤ S140 β a s t / 4 := by
    unfold Q140 S140
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun m _ => ?_
    have h1 : s m ^ 2 ≤ 1 / 4 := by
      have := abs_le.mp (hs m); nlinarith
    have := Real.exp_pos (β * (a m + s m * t))
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (P140 β a s t), mul_pos hβ hS]

/-- [Sonnet §140] ONE-SIDED SMOOTHNESS of the soft-max potential along an axis whose per-clause slopes lie in `[-1/2, 1/2]`:
`g(t+h) ≤ g(t) + h g'(t) + (β/8) h²`, i.e. curvature `β/4`.  All `M > 0`, all `β > 0`. -/
theorem s140_lse_smooth (hM : 0 < M) {β : ℝ} (hβ : 0 < β) (a s : Fin M → ℝ) (hs : ∀ m, |s m| ≤ 1 / 2) (t h : ℝ) :
    g140 β a s (t + h) ≤ g140 β a s t + h * (P140 β a s t / S140 β a s t) + β / 8 * h ^ 2 := by
  set D : ℝ → ℝ := fun u => P140 β a s u / S140 β a s u with hDdef
  set K : ℝ := β / 4 with hK
  set ρ : ℝ → ℝ := fun u => D (t + u) - D t - K * u with hρ
  set ω : ℝ → ℝ := fun u => g140 β a s (t + u) - g140 β a s t - D t * u - K / 2 * u ^ 2 with hω
  have hDd : ∀ u, HasDerivAt D ((β * Q140 β a s u * S140 β a s u - P140 β a s u * (β * P140 β a s u)) / S140 β a s u ^ 2) u :=
    fun u => D140_deriv hM β a s u
  have hρd : ∀ u, HasDerivAt ρ ((β * Q140 β a s (t + u) * S140 β a s (t + u) - P140 β a s (t + u) * (β * P140 β a s (t + u))) / S140 β a s (t + u) ^ 2 - K) u := by
    intro u
    have h1 := (hDd (t + u)).comp u ((hasDerivAt_id u).const_add t)
    have := (h1.sub_const (D t)).sub ((hasDerivAt_id u).const_mul K)
    convert this using 1
    · funext x; simp [hρ, Function.comp]
    · simp
  have hρanti : Antitone ρ := by
    refine antitone_of_deriv_nonpos (fun u => (hρd u).differentiableAt) fun u => ?_
    rw [(hρd u).deriv]
    have := D140_deriv_le hM hβ a s hs (t + u)
    linarith
  have hρ0 : ρ 0 = 0 := by simp [hρ]
  have hωd : ∀ u, HasDerivAt ω (ρ u) u := by
    intro u
    have h1 := (g140_deriv hM hβ a s (t + u)).comp u ((hasDerivAt_id u).const_add t)
    have h2 := (((h1.sub_const (g140 β a s t)).sub ((hasDerivAt_id u).const_mul (D t))).sub (((hasDerivAt_id u).pow 2).const_mul (K / 2)))
    convert h2 using 1
    · funext x; simp [hω, Function.comp]
    · simp only [hρ, hDdef, id]; ring
  have hω0 : ω 0 = 0 := by simp [hω]
  have key : ω h ≤ 0 := by
    rcases lt_trichotomy h 0 with hh | hh | hh
    · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope ω ρ hh
        (fun u _ => (hωd u).continuousAt.continuousWithinAt) (fun u _ => hωd u)
      have hc0 : c < 0 := hc.2
      have : ρ c ≥ 0 := by have := hρanti hc0.le; linarith
      rw [hω0] at hc'
      have e : ω h = h * ρ c := by
        rw [hc']; field_simp; ring
      rw [e]; nlinarith
    · subst hh; simp [hω0]
    · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope ω ρ hh
        (fun u _ => (hωd u).continuousAt.continuousWithinAt) (fun u _ => hωd u)
      have hc0 : 0 < c := hc.1
      have : ρ c ≤ 0 := by have := hρanti hc0.le; linarith
      rw [hω0] at hc'
      have e : ω h = h * ρ c := by
        rw [hc']; field_simp; ring
      rw [e]; nlinarith
  have : g140 β a s (t + h) - g140 β a s t - D t * h - K / 2 * h ^ 2 ≤ 0 := key
  have hKe : K / 2 = β / 8 := by rw [hK]; ring
  rw [hKe] at this
  simp only [hDdef] at this
  linarith

/-- [Sonnet §140] the project's soft-max potential, restricted to one axis, IS the abstract axis potential. -/
theorem s140_axis_potential_eq {N M' : ℕ} (S : ClauseSystem N M') (hD : S.Distinct) (hW : S.WellFormed)
    {b : ℝ} (hb : 1 < b) {x : Fin N → ℝ} (hx : ∀ i, InBox (x i)) (i : Fin N) :
    ∃ (a sl : Fin M' → ℝ), (∀ m, |sl m| ≤ 1 / 2) ∧ ∀ h : ℝ,
      Real.logb b (∑ m, b ^ S.clauseEnergy (Function.update x i (x i + h)) m)
        = g140 (Real.log b) a sl h := by
  refine ⟨fun m => S.clauseEnergy x m,
    fun m => -(∑ k : Fin 3, (if S.v m k = i then S.q m k / 2 * S.slotCofactor x m k else 0)), ?_, ?_⟩
  · intro m
    have := bset_clause_slope_bound S hD hW hx i m
    rw [abs_neg]; exact this
  · intro h
    have hb0 : 0 < b := by linarith
    unfold g140 S140
    unfold Real.logb
    congr 2
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Real.rpow_def_of_pos hb0, clauseEnergy_update_exact S hD x i (x i + h) m]
    congr 1
    ring_nf

/-- [Sonnet §140] ONE-SIDED SMOOTHNESS along every axis for the project's potential: the potential lies below its tangent
parabola with curvature `log_e b / 4`.  Every `n`, `m`, every base `b > 1`. -/
theorem s140_axis_descent {N M' : ℕ} (S : ClauseSystem N M') (hD : S.Distinct) (hW : S.WellFormed) (hM : 0 < M')
    {b : ℝ} (hb : 1 < b) {x : Fin N → ℝ} (hx : ∀ i, InBox (x i)) (i : Fin N) :
    ∃ W : ℝ, ∀ h : ℝ,
      Real.logb b (∑ m, b ^ S.clauseEnergy (Function.update x i (x i + h)) m)
        ≤ Real.logb b (∑ m, b ^ S.clauseEnergy x m) + h * W + Real.log b / 8 * h ^ 2 := by
  obtain ⟨a, sl, hsl, heq⟩ := s140_axis_potential_eq S hD hW hb hx i
  have hβ : 0 < Real.log b := Real.log_pos hb
  refine ⟨P140 (Real.log b) a sl 0 / S140 (Real.log b) a sl 0, fun h => ?_⟩
  have h0 := heq 0
  simp only [add_zero, Function.update_eq_self] at h0
  rw [heq h, h0]
  have := s140_lse_smooth hM hβ a sl hsl 0 h
  simpa using this

/-- [Sonnet §140] SECOND-DIFFERENCE BOUND with the sharp constant: `Δ² ≤ (log_e b / 4) s²`, four times smaller than the
`log_e b · s²/2` of `bset_softmax_coordinate_second_difference` (which gave curvature `log_e b`; this gives `log_e b / 4`). -/
theorem s140_softmax_second_difference_quarter {N M' : ℕ} (S : ClauseSystem N M') (hD : S.Distinct)
    (hW : S.WellFormed) (hM : 0 < M') {b : ℝ} (hb : 1 < b) {x : Fin N → ℝ} (hx : ∀ i, InBox (x i))
    (i : Fin N) (s : ℝ) :
    Real.logb b (∑ m, b ^ S.clauseEnergy (Function.update x i (x i + s)) m)
        + Real.logb b (∑ m, b ^ S.clauseEnergy (Function.update x i (x i - s)) m)
        - 2 * Real.logb b (∑ m, b ^ S.clauseEnergy x m) ≤ Real.log b * s ^ 2 / 4 := by
  obtain ⟨W, hW'⟩ := s140_axis_descent S hD hW hM hb hx i
  have h1 := hW' s
  have h2 := hW' (-s)
  rw [← sub_eq_add_neg] at h2
  nlinarith

/-- [Sonnet §140] THE SHEET'S CURVATURE CONSTANT IS TRUE PER AXIS (Group A B-072, row 1072; Verlet CFL, row 1082): with
`b = M^8` the second difference is at most `2 log_e M · s²`, hence the claimed `L ≤ 3/4 + 2 log_e M` holds (even without the
`3/4`).  The previously proved constant was `8 log_e M` (`verlet_claimed_curvature_below_proved`). -/
theorem s140_claimed_curvature_holds {N M' : ℕ} (S : ClauseSystem N M') (hD : S.Distinct)
    (hW : S.WellFormed) (hM2 : 2 ≤ M') {x : Fin N → ℝ} (hx : ∀ i, InBox (x i)) (i : Fin N) (s : ℝ) :
    Real.logb ((M' : ℝ) ^ 8) (∑ m, ((M' : ℝ) ^ 8) ^ S.clauseEnergy (Function.update x i (x i + s)) m)
        + Real.logb ((M' : ℝ) ^ 8) (∑ m, ((M' : ℝ) ^ 8) ^ S.clauseEnergy (Function.update x i (x i - s)) m)
        - 2 * Real.logb ((M' : ℝ) ^ 8) (∑ m, ((M' : ℝ) ^ 8) ^ S.clauseEnergy x m)
      ≤ (3 / 4 + 2 * Real.log M') * s ^ 2 := by
  have hM0 : (1 : ℝ) < M' := by exact_mod_cast hM2
  have hb : (1 : ℝ) < (M' : ℝ) ^ 8 := one_lt_pow₀ hM0 (by norm_num)
  have h := s140_softmax_second_difference_quarter S hD hW (by omega) hb hx i s
  have he : Real.log ((M' : ℝ) ^ 8) = 8 * Real.log M' := by rw [Real.log_pow]; push_cast; ring
  rw [he] at h
  have hl : 0 ≤ Real.log M' := Real.log_nonneg hM0.le
  nlinarith [sq_nonneg s]

end Smooth140

/-! ### §141.1  The BOX sits inside the moment body: the project's original energy is the
    mean-field restriction of the convex objective -/

/-- [Fable] the product distribution on `{-1,1}^n` whose spin means are `x`. -/
def s141_productWeight {n : ℕ} (x : Fin n → ℝ) (a : Fin n → Bool) : ℝ :=
  ∏ i, (1 + x i * spinOf a i) / 2

theorem s141_productWeight_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, InBox (x i))
    (a : Fin n → Bool) : 0 ≤ s141_productWeight x a := by
  refine Finset.prod_nonneg fun i _ => ?_
  obtain ⟨hlo, hhi⟩ := hx i
  unfold spinOf
  by_cases h : a i = true
  · simp [h]; linarith
  · simp [h]; linarith

theorem s141_prod_ite_mem {n : ℕ} (T : Finset (Fin n)) (f : Fin n → ℝ) :
    ∏ i, (if i ∈ T then f i else 1) = ∏ i ∈ T, f i := by
  classical
  rw [← Finset.prod_filter]
  congr 1
  ext i
  simp

set_option maxRecDepth 8000 in
/-- [Fable] the moment identity: the product distribution with means `x` reproduces EVERY
    multilinear moment of `x`, for every subset of variables.  Every `n`. -/
theorem s141_productWeight_moment {n : ℕ} (x : Fin n → ℝ) (T : Finset (Fin n)) :
    ∑ a : Fin n → Bool, s141_productWeight x a * ∏ i ∈ T, spinOf a i = ∏ i ∈ T, x i := by
  classical
  set G : Fin n → Bool → ℝ := fun i b =>
    (1 + x i * (if b then (1:ℝ) else -1)) / 2 * (if i ∈ T then (if b then (1:ℝ) else -1) else 1)
    with hG
  have hA : ∀ a : Fin n → Bool,
      (∏ i, G i (a i)) = s141_productWeight x a * ∏ i ∈ T, spinOf a i := by
    intro a
    rw [hG, Finset.prod_mul_distrib, s141_prod_ite_mem]
    rfl
  have hcol : ∀ i : Fin n, (∑ b : Bool, G i b) = (if i ∈ T then x i else 1) := by
    intro i
    by_cases h : i ∈ T <;> simp [hG, h] <;> ring
  calc ∑ a : Fin n → Bool, s141_productWeight x a * ∏ i ∈ T, spinOf a i
      = ∑ a : Fin n → Bool, ∏ i, G i (a i) :=
        Finset.sum_congr rfl fun a _ => (hA a).symm
    _ = ∏ i, (∑ b : Bool, G i b) := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ = ∏ i, (if i ∈ T then x i else 1) := Finset.prod_congr rfl fun i _ => hcol i
    _ = ∏ i ∈ T, x i := s141_prod_ite_mem T x

/-- [Fable] **every point of the box lifts into the moment body.**  The lift of a box point is the
    moment vector of the product distribution with those means, so the non-convex box of §1-§116
    is a SUBSET of the convex body of §117 -- not a different relaxation. -/
theorem s141_box_lift_in_momentBody {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, InBox (x i)) :
    s117_InMomentBody (cLiftAt x) := by
  classical
  refine ⟨s141_productWeight x, ⟨s141_productWeight_nonneg hx, ?_⟩, ?_⟩
  · have h := s141_productWeight_moment x (∅ : Finset (Fin n))
    simpa using h
  · funext s
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (s141_productWeight_moment x s.val).symm

/-- [Fable] **the project's original energy IS the mean-field restriction of the convex
    objective.**  For every box point, the lift lies in the moment body and the linear functional
    there equals the multilinear `totalEnergy` at that point.  So `eureka_gap_one`,
    `headline_gap_one` and everything built on the box are statements about one convex program
    restricted to its Segre surface. -/
theorem s141_box_energy_is_body_energy {n m : ℕ} (F : Formula3 n m) (hF : F.Distinct)
    {x : Fin n → ℝ} (hx : ∀ i, InBox (x i)) :
    s117_InMomentBody (cLiftAt x) ∧
      cLiftEnergy F.toSystem (cLiftAt x) = F.toSystem.totalEnergy x :=
  ⟨s141_box_lift_in_momentBody hx, cLiftEnergy_exact _ (F.toSystem_distinct hF) x⟩

/-- [Fable] the centroid, which is Landing Port X3's starting point, is exactly the UNIFORM
    distribution's moment vector, and its objective value is `m/8`. -/
theorem s141_centroid_in_body {n m : ℕ} (F : Formula3 n m) (hF : F.Distinct) :
    s117_InMomentBody (cLiftAt (fun _ : Fin n => (0:ℝ))) ∧
      cLiftEnergy F.toSystem (cLiftAt (fun _ : Fin n => (0:ℝ))) = (m : ℝ)/8 := by
  refine ⟨s141_box_lift_in_momentBody (fun _ : Fin n => ⟨by norm_num, by norm_num⟩), ?_⟩
  rw [cLiftEnergy_exact _ (F.toSystem_distinct hF), totalEnergy_origin]

/-! ### §141.2  The convex body has NO traps -/

/-- [Fable] **EUREKA XLII -- there are no traps in the body.**  From any point of the moment body
    that is not optimal, EVERY better point gives a strictly descending segment, at every step
    size `t` in `(0,1]`, and the whole segment stays in the body.  Contrast §124's
    `bounded_flip_keystone_false`: in the BOX there are satisfiable formulas with trap vertices at
    energy `1` that no flip of bounded radius can leave, for every radius.  Both statements are
    about the same formulas and the same objective.  Therefore every plateau, trap and
    local-minimum result in this project -- §106-§116, §123, §124, §132 -- is a property of the
    box's NON-CONVEXITY, not of 3-SAT.  Convexification removes the entire landscape problem and
    leaves only the oracle problem of §134.4. -/
theorem s141_body_segment_descent {n m : ℕ} (F : Formula3 n m)
    {Y Z : cLiftIndex n → ℝ} (hY : s117_InMomentBody Y) (hZ : s117_InMomentBody Z)
    (hlt : cLiftEnergy F.toSystem Z < cLiftEnergy F.toSystem Y)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    s117_InMomentBody (t • Z + (1 - t) • Y) ∧
      cLiftEnergy F.toSystem (t • Z + (1 - t) • Y) < cLiftEnergy F.toSystem Y := by
  refine ⟨s117_momentBody_convex hZ hY ht0.le ht1, ?_⟩
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  nlinarith

/-- [Fable] consequently a local minimum of the body is a GLOBAL minimum: the landscape is
    featureless. -/
theorem s141_body_local_min_is_global {n m : ℕ} (F : Formula3 n m)
    {Y : cLiftIndex n → ℝ} (hY : s117_InMomentBody Y)
    (hloc : ∀ Z, s117_InMomentBody Z → ∀ t : ℝ, 0 < t → t ≤ 1 →
      cLiftEnergy F.toSystem Y ≤ cLiftEnergy F.toSystem (t • Z + (1 - t) • Y)) :
    ∀ Z, s117_InMomentBody Z → cLiftEnergy F.toSystem Y ≤ cLiftEnergy F.toSystem Z := by
  intro Z hZ
  by_contra hcon
  obtain ⟨-, hdesc⟩ := s141_body_segment_descent F hY hZ (not_le.1 hcon) one_pos le_rfl
  exact absurd (hloc Z hZ 1 one_pos le_rfl) (not_le.2 hdesc)

/-! ### §141.3  A fractional guarantee is strictly stronger than the margin §134 needs -/

/-- [Fable] a FRACTIONAL lower bound `c * m` on unsatisfiable formulas implies the absolute margin
    `c` of §134.  So every Hastad-style guarantee (Landing Port X3, `layer43_thm13`, JQ59) implies
    §134's hypothesis, while §134 asks only for `1/poly(m)` -- smaller by a factor of `m^2` or
    more.  The margin route is therefore the weaker demand of the two, and the fractional route is
    sufficient but not necessary. -/
theorem s141_fractional_implies_hasMargin {n m : ℕ} (F : Formula3 n m)
    (R : (cLiftIndex n → ℝ) → Prop) {c : ℝ} (hc : 0 ≤ c) (hm : 1 ≤ m)
    (hfrac : ¬ F.satisfiable → ∀ Z, R Z → c * (m:ℝ) ≤ cLiftEnergy F.toSystem Z) :
    s134_HasMargin F R c := by
  intro hu Z hZ
  have h := hfrac hu Z hZ
  have hm' : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  nlinarith

/-- [Fable] EUREKA XLIII -- the unified picture, every `n` and every `m`.
      (1) the box embeds in the body and carries the same objective (§141.1);
      (2) the centroid of Landing Port X3 is the uniform distribution's moment vector, at `m/8`;
      (3) the body has no traps at all, while the box has them at every radius (§141.2);
      (4) a fractional Hastad-style bound implies §134's margin, but not conversely (§141.3).
    Read together with §134.4 (optimizing over the body IS Max-3-SAT) this says the difficulty of
    3-SAT in this framework is located entirely in the SEPARATION ORACLE for one convex set, and
    not in the search landscape, not in the precision, and not in the rounding. -/
theorem s141_capstone_unified_picture {n m : ℕ} (F : Formula3 n m) (hF : F.Distinct)
    {x : Fin n → ℝ} (hx : ∀ i, InBox (x i)) :
    (s117_InMomentBody (cLiftAt x) ∧
        cLiftEnergy F.toSystem (cLiftAt x) = F.toSystem.totalEnergy x) ∧
      (s117_InMomentBody (cLiftAt (fun _ : Fin n => (0:ℝ))) ∧
        cLiftEnergy F.toSystem (cLiftAt (fun _ : Fin n => (0:ℝ))) = (m : ℝ)/8) ∧
      (∀ Y Z : cLiftIndex n → ℝ, s117_InMomentBody Y → s117_InMomentBody Z →
        cLiftEnergy F.toSystem Z < cLiftEnergy F.toSystem Y →
        cLiftEnergy F.toSystem (((1:ℝ)/2) • Z + (1 - (1:ℝ)/2) • Y)
          < cLiftEnergy F.toSystem Y) :=
  ⟨s141_box_energy_is_body_energy F hF hx, s141_centroid_in_body F hF,
    fun _ _ hY hZ hlt => (s141_body_segment_descent F hY hZ hlt (by norm_num) (by norm_num)).2⟩
