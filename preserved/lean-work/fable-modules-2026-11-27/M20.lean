import Base

noncomputable section

/-! # §110  Sheet 004 (Layer 39) resolved: the 2D dual-base manifold, the quartic/Manders–Adleman
    Diophantine bridge, the closed-form soft-max, and why the Layer-39 programme meets the §106–§109
    trap head-on.  [Fable, 2026-11-27T05:40:00Z]

    Every CLAIM tag of Sheet 004 (claims 131–164, plus the repeats 002/038/046/104/105/122) is a
    MATTER here: each is either proved, proved in a corrected form with the displayed form refuted,
    or carried as an explicitly stated citation receipt with its formalizable kernel proved. -/

/-! ### §110.1  the dual-base gauge: `S(b,c)`, `κ(c)`, `Λ_{b,c}`, `L_{b,c}`

    Project convention: no logarithm ever appears without its base named.  The variable probe base
    is `b`, the constant anchor base is `c`, and the corrective term that the sheet writes `ln c`
    is carried here as `κ(c) = (log_c e)⁻¹`. -/

/-- [Fable] CLAIM 131, scale factor of the 2D base manifold: `S(b,c) = log_c b`. -/
def dbScale (b c : ℝ) : ℝ := Real.logb c b

/-- [Fable] CLAIM 131, constant-base corrective factor `κ(c) = (log_c e)⁻¹` (the sheet's `ln c`). -/
def dbKappa (c : ℝ) : ℝ := (Real.logb c (Real.exp 1))⁻¹

/-- [Fable] CLAIM 131/132, un-cancelled relative dual-base logarithm `Λ_{b,c}(X) = log_b X`. -/
def dbLam (b X : ℝ) : ℝ := Real.logb b X

/-- [Fable] CLAIM 002, universal dual-base operator `L_{b,c}(X) = κ(c) · S(b,c) · Λ_{b,c}(X)`. -/
def dbUniv (b c X : ℝ) : ℝ := dbKappa c * dbScale b c * dbLam b X

theorem s110_dbScale_eq (b c : ℝ) : dbScale b c = Real.log b / Real.log c := rfl

theorem s110_dbLam_eq (b X : ℝ) : dbLam b X = Real.log X / Real.log b := rfl

theorem s110_dbKappa_eq (c : ℝ) : dbKappa c = Real.log c := by
  simp [dbKappa, Real.logb, Real.log_exp]

/-- [Fable] the sheet's recurring product `(ln c) S(b,c)` is exactly the base-`b` normaliser. -/
theorem s110_kappa_scale (b : ℝ) {c : ℝ} (hc : Real.log c ≠ 0) :
    dbKappa c * dbScale b c = Real.log b := by
  rw [s110_dbKappa_eq, s110_dbScale_eq]
  field_simp

/-- [Fable] CLAIM 002 (strengthened): the universal operator `L_{b,c}` is INDEPENDENT of both bases.
    It is the same function of `X` for every gauge `(b,c)` in `(1,∞)²`. -/
theorem s110_claim002_dbUniv_gauge_independent {b c b' c' : ℝ} (X : ℝ)
    (hb : Real.log b ≠ 0) (hc : Real.log c ≠ 0) (hb' : Real.log b' ≠ 0) (hc' : Real.log c' ≠ 0) :
    dbUniv b c X = dbUniv b' c' X := by
  unfold dbUniv
  rw [s110_kappa_scale b hc, s110_kappa_scale b' hc', s110_dbLam_eq, s110_dbLam_eq]
  field_simp

/-- [Fable] CLAIM 002, normal form: `L_{b,c}(X) = κ(c) · Λ_{c,c}(X)`, i.e. the operator is already
    the anchor-base logarithm rescaled by its own corrective factor — no `b` enters. -/
theorem s110_claim002_dbUniv_normal_form {b c : ℝ} (X : ℝ)
    (hb : Real.log b ≠ 0) (hc : Real.log c ≠ 0) :
    dbUniv b c X = dbKappa c * dbLam c X := by
  unfold dbUniv
  rw [s110_kappa_scale b hc, s110_dbKappa_eq, s110_dbLam_eq, s110_dbLam_eq]
  field_simp

/-- [Fable] CLAIM 131: change of gauge.  The relative logarithm at probe base `b` is the anchor-base
    logarithm divided by the scale factor — the defining consistency of the 2D manifold. -/
theorem s110_claim131_relative_gauge {b c : ℝ} (X : ℝ)
    (hb : Real.log b ≠ 0) (hc : Real.log c ≠ 0) :
    dbLam c X / dbScale b c = dbLam b X := by
  rw [s110_dbLam_eq, s110_dbScale_eq, s110_dbLam_eq]
  field_simp

/-- [Fable] monotonicity of `Λ_{b,·}` for `1 < b` (used by every sandwich below). -/
theorem s110_dbLam_le_dbLam {b x y : ℝ} (hb : 1 < b) (hx : 0 < x) (hxy : x ≤ y) :
    dbLam b x ≤ dbLam b y := by
  have hlog : 0 < Real.log b := Real.log_pos hb
  have h1 : Real.log x ≤ Real.log y := Real.log_le_log hx hxy
  rw [s110_dbLam_eq, s110_dbLam_eq, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos.mpr hlog))

/-- [Fable] `Λ_{b,c}(b^y) = y` for `1 < b`. -/
theorem s110_dbLam_rpow_self {b : ℝ} (hb : 1 < b) (y : ℝ) : dbLam b (b ^ y) = y := by
  have hlog : 0 < Real.log b := Real.log_pos hb
  rw [s110_dbLam_eq, Real.log_rpow (by linarith : (0:ℝ) < b)]
  field_simp

/-- [Fable] CLAIM 038: the dual-base complexity degree is an exact invariant of the whole 2D
    manifold — every gauge `(b,c)` returns the same degree. -/
theorem s110_claim038_degree_invariant {b b' : ℝ} (T Nn : ℝ)
    (hb : Real.log b ≠ 0) (hb' : Real.log b' ≠ 0) (hN : Real.log Nn ≠ 0) :
    dbLam b T / dbLam b Nn = dbLam b' T / dbLam b' Nn := by
  rw [s110_dbLam_eq, s110_dbLam_eq, s110_dbLam_eq, s110_dbLam_eq]
  field_simp

/-- [Fable] CLAIM 142: a radix upgrade `b ↦ b^α` scales the scale factor linearly and compresses
    the representation depth by `1/α`. -/
theorem s110_claim142_radix_power_scaling {b : ℝ} (c α : ℝ) (hb : 0 < b) :
    dbScale (b ^ α) c = α * dbScale b c ∧ ∀ X, dbLam (b ^ α) X = dbLam b X / α := by
  refine ⟨?_, fun X => ?_⟩
  · rw [s110_dbScale_eq, s110_dbScale_eq, Real.log_rpow hb]; ring
  · rw [s110_dbLam_eq, s110_dbLam_eq, Real.log_rpow hb]
    rw [div_div]
    ring_nf

/-- [Fable] CLAIM 142 (degree part): the complexity degree is also invariant under every radix
    upgrade `b ↦ b^α`, `α ≠ 0`. -/
theorem s110_claim142_degree_invariant_under_radix {b : ℝ} (α T Nn : ℝ) (hb : 0 < b)
    (hα : α ≠ 0) (hblog : Real.log b ≠ 0) (hN : Real.log Nn ≠ 0) :
    dbLam (b ^ α) T / dbLam (b ^ α) Nn = dbLam b T / dbLam b Nn := by
  obtain ⟨-, h2⟩ := s110_claim142_radix_power_scaling (b := b) 0 α hb
  rw [h2 T, h2 Nn, s110_dbLam_eq, s110_dbLam_eq]
  field_simp

/-! ### §110.2  the radix flow PDE: CLAIM 132, 140, 141 with GENUINE derivatives

    The sheet states the two sensitivities as definitions.  Here they are theorems about Mathlib's
    `deriv`, and the displayed boxed PDE of CLAIM 140 is then settled: as displayed it is FALSE
    (it carries one factor `S(b,c)` too many), and the corrected conservation law is proved. -/

/-- [Fable] CLAIM 132, radix sensitivity flow: `∂Λ_{b,c}(X)/∂b = −Λ_{b,c}(X) · log_b(e) / b`. -/
theorem s110_claim132_radix_flow {b : ℝ} (X : ℝ) (hb0 : 0 < b) (hblog : Real.log b ≠ 0) :
    HasDerivAt (fun t => dbLam t X) (-(dbLam b X) * dbLam b (Real.exp 1) / b) b := by
  have h1 : HasDerivAt Real.log b⁻¹ b := Real.hasDerivAt_log (ne_of_gt hb0)
  have h2 : HasDerivAt (fun t => (Real.log t)⁻¹) (-b⁻¹ / (Real.log b) ^ 2) b := h1.inv hblog
  have h3 := h2.const_mul (Real.log X)
  have hfun : (fun t => dbLam t X) = fun t => Real.log X * (Real.log t)⁻¹ := by
    funext t; rw [s110_dbLam_eq]; ring
  rw [hfun]
  convert h3 using 1
  rw [s110_dbLam_eq, s110_dbLam_eq, Real.log_exp]
  field_simp

/-- [Fable] CLAIM 141, data sensitivity: `∂Λ_{b,c}(X)/∂X = log_b(e) / X`. -/
theorem s110_claim141_data_flow (b : ℝ) {X : ℝ} (hX : X ≠ 0) :
    HasDerivAt (fun t => dbLam b t) (dbLam b (Real.exp 1) / X) X := by
  have h1 : HasDerivAt Real.log X⁻¹ X := Real.hasDerivAt_log hX
  have h2 := h1.div_const (Real.log b)
  have hfun : (fun t => dbLam b t) = fun t => Real.log t / Real.log b := by
    funext t; rw [s110_dbLam_eq]
  rw [hfun]
  convert h2 using 1
  rw [s110_dbLam_eq, Real.log_exp]
  field_simp

/-- [Fable] CLAIM 141, scaled form: `X · ∂Λ/∂X = log_b(e) = 1/((ln c) S(b,c))`. -/
theorem s110_claim141_data_scaled (b : ℝ) {X : ℝ} (hX : X ≠ 0) :
    X * deriv (fun t => dbLam b t) X = dbLam b (Real.exp 1) := by
  rw [(s110_claim141_data_flow b hX).deriv]
  field_simp

/-- [Fable] CLAIM 132, scaled form: `b · ∂Λ/∂b = −Λ_{b,c}(X) · log_b(e)`. -/
theorem s110_claim132_radix_scaled {b : ℝ} (X : ℝ) (hb0 : 0 < b) (hblog : Real.log b ≠ 0) :
    b * deriv (fun t => dbLam t X) b = -(dbLam b X) * dbLam b (Real.exp 1) := by
  rw [(s110_claim132_radix_flow X hb0 hblog).deriv]
  field_simp

/-- [Fable] CLAIM 140, CORRECTED conservation PDE (this is the form the sheet's own
    `pnp_dualbase_dioph_thm2` states, and it is TRUE):
    `b ∂Λ/∂b + Λ · (X ∂Λ/∂X) = 0` identically on the whole 2D base manifold. -/
theorem s110_claim140_radix_data_conservation {b X : ℝ} (hb0 : 0 < b) (hblog : Real.log b ≠ 0)
    (hX : X ≠ 0) :
    b * deriv (fun t => dbLam t X) b + dbLam b X * (X * deriv (fun t => dbLam b t) X) = 0 := by
  rw [s110_claim132_radix_scaled X hb0 hblog, s110_claim141_data_scaled b hX]
  ring

/-- [Fable] CLAIM 140, the DISPLAYED boxed form `b · S(b,c) · ∂Λ/∂b + X · ∂Λ/∂X · Λ = 0` is not an
    identity: its left-hand side equals `Λ_{b,c}(X) · log_b(e) · (1 − S(b,c))`. -/
theorem s110_claim140_displayed_defect {b c X : ℝ} (hb0 : 0 < b) (hblog : Real.log b ≠ 0)
    (hX : X ≠ 0) :
    dbScale b c * (b * deriv (fun t => dbLam t X) b)
        + dbLam b X * (X * deriv (fun t => dbLam b t) X)
      = dbLam b X * dbLam b (Real.exp 1) * (1 - dbScale b c) := by
  rw [s110_claim132_radix_scaled X hb0 hblog, s110_claim141_data_scaled b hX]
  ring

/-- [Fable] CLAIM 140, exact criterion: the displayed form holds exactly on the diagonal `b = c`
    (`S = 1`) or at the unit datum (`Λ = 0`), and nowhere else. -/
theorem s110_claim140_displayed_iff {b c X : ℝ} (hb : 1 < b) (hb0 : 0 < b)
    (hblog : Real.log b ≠ 0) (hX : X ≠ 0) :
    (dbScale b c * (b * deriv (fun t => dbLam t X) b)
        + dbLam b X * (X * deriv (fun t => dbLam b t) X) = 0)
      ↔ (dbScale b c = 1 ∨ dbLam b X = 0) := by
  have hlog : 0 < Real.log b := Real.log_pos hb
  have hle : dbLam b (Real.exp 1) ≠ 0 := by
    rw [s110_dbLam_eq, Real.log_exp]
    positivity
  rw [s110_claim140_displayed_defect hb0 hblog hX]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h1 | h2
    · rcases mul_eq_zero.1 h1 with h3 | h4
      · exact Or.inr h3
      · exact absurd h4 hle
    · exact Or.inl (by linarith)
  · rintro (h | h)
    · rw [h]; ring
    · rw [h]; ring

/-- [Fable] CLAIM 140, REFUTED as displayed: a concrete gauge `(b,c) = (4,2)` at the datum `X = 4`
    where the boxed PDE fails.  (The corrected law above holds there, as everywhere.) -/
theorem s110_claim140_displayed_false :
    ∃ b c X : ℝ, 1 < b ∧ 1 < c ∧ 0 < X ∧
      dbScale b c * (b * deriv (fun t => dbLam t X) b)
        + dbLam b X * (X * deriv (fun t => dbLam b t) X) ≠ 0 := by
  refine ⟨4, 2, 4, by norm_num, by norm_num, by norm_num, ?_⟩
  have hlog4 : (0:ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hl2 : Real.log 2 ≠ 0 := ne_of_gt hlog2
  have h4 : Real.log (4:ℝ) = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ (2:ℕ) by norm_num, Real.log_pow]
    push_cast
    ring
  intro hcon
  rcases (s110_claim140_displayed_iff (b := 4) (c := 2) (X := 4) (by norm_num) (by norm_num)
    (ne_of_gt hlog4) (by norm_num)).1 hcon with h | h
  · rw [s110_dbScale_eq] at h
    field_simp at h
    rw [h4] at h
    linarith
  · rw [s110_dbLam_eq, div_self (ne_of_gt hlog4)] at h
    exact absurd h one_ne_zero

/-! ### §110.3  the Diophantine bridge: CLAIM 136–139, 152–155, and the FULL `(N, M)` isomorphism

    The sheet's own `pnp_dualbase_dioph_thm6` proves the sum-of-squares lock for ONE variable and
    ONE clause energy.  Here it is proved for every `N` and `M` at once, as an exact equivalence
    with satisfiability of the formula. -/

/-- [Fable] CLAIM 152, the single quartic Diophantine polynomial of a 3-CNF:
    `D_Φ(x) = Σ_i (x_i² − 1)² + Σ_m (8 C̃_m(x))²`. -/
def dPhi {n m : ℕ} (F : Formula3 n m) (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (x i ^ 2 - 1) ^ 2) + ∑ j : Fin m, (8 * F.toSystem.clauseEnergy x j) ^ 2

/-- [Fable] CLAIM 153 (first half): `D_Φ` is a sum of squares, hence non-negative everywhere. -/
theorem s110_claim153_dPhi_nonneg {n m : ℕ} (F : Formula3 n m) (x : Fin n → ℝ) : 0 ≤ dPhi F x := by
  have h1 : (0:ℝ) ≤ ∑ i : Fin n, (x i ^ 2 - 1) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have h2 : (0:ℝ) ≤ ∑ j : Fin m, (8 * F.toSystem.clauseEnergy x j) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  unfold dPhi
  linarith

/-- [Fable] CLAIM 153 (second half), all `N`, `M`: `D_Φ(x) = 0` iff `x` is a Boolean vertex AND
    every clause energy vanishes. -/
theorem s110_claim153_dPhi_eq_zero_iff {n m : ℕ} (F : Formula3 n m) (x : Fin n → ℝ) :
    dPhi F x = 0 ↔ (IsBoolVertex x ∧ ∀ j, F.toSystem.clauseEnergy x j = 0) := by
  constructor
  · intro h
    have h1 : (0:ℝ) ≤ ∑ i : Fin n, (x i ^ 2 - 1) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have h2 : (0:ℝ) ≤ ∑ j : Fin m, (8 * F.toSystem.clauseEnergy x j) ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    unfold dPhi at h
    have e1 : (∑ i : Fin n, (x i ^ 2 - 1) ^ 2) = 0 := by linarith
    have e2 : (∑ j : Fin m, (8 * F.toSystem.clauseEnergy x j) ^ 2) = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)] at e1
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)] at e2
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have hi := sq_eq_zero_iff.mp (e1 i (Finset.mem_univ i))
      have hfac : (x i - 1) * (x i + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 hfac with h' | h'
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · have hj := sq_eq_zero_iff.mp (e2 j (Finset.mem_univ j))
      linarith
  · rintro ⟨hv, he⟩
    have e1 : (∑ i : Fin n, (x i ^ 2 - 1) ^ 2) = 0 := Finset.sum_eq_zero fun i _ => by
      rcases hv i with h | h <;> rw [h] <;> norm_num
    have e2 : (∑ j : Fin m, (8 * F.toSystem.clauseEnergy x j) ^ 2) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [he j]; norm_num
    unfold dPhi
    rw [e1, e2]
    ring

/-- [Fable] CLAIM 138, all `N`, `M`: 3-SAT is EXACTLY the solvability of the single quartic
    Diophantine equation `D_Φ(x) = 0`, and every solution automatically lies in `{-1,+1}^N`. -/
theorem s110_claim138_sat_iff_dPhi_zero {n m : ℕ} (F : Formula3 n m) :
    F.satisfiable ↔ ∃ x : Fin n → ℝ, dPhi F x = 0 := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨spinOf a, (s110_claim153_dPhi_eq_zero_iff F _).2 ⟨spinOf_isBoolVertex a, fun j => ?_⟩⟩
    exact (claim019_clause_energy_zero_iff_sat _ _ _).2 ((F.clauseSat_spinOf_iff a j).2 (ha j))
  · rintro ⟨x, hx⟩
    obtain ⟨hv, he⟩ := (s110_claim153_dPhi_eq_zero_iff F x).1 hx
    exact (F.satisfiable_iff_vertex).2
      ⟨x, hv, fun j => (claim019_clause_energy_zero_iff_sat _ _ _).1 (he j)⟩

/-- [Fable] CLAIM 154, Archimedean coercivity: the integrality block alone bounds `D_Φ` from
    below, so every zero of `D_Φ` has naive height `0` (`|x_i| = 1` for all `i`). -/
theorem s110_claim154_height_coercive {n m : ℕ} (F : Formula3 n m) (x : Fin n → ℝ) :
    (∑ i : Fin n, (x i ^ 2 - 1) ^ 2) ≤ dPhi F x := by
  have h2 : (0:ℝ) ≤ ∑ j : Fin m, (8 * F.toSystem.clauseEnergy x j) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  unfold dPhi
  linarith

/-- [Fable] CLAIM 154, height-zero submanifold. -/
theorem s110_claim154_zero_forces_unit_height {n m : ℕ} (F : Formula3 n m) (x : Fin n → ℝ)
    (h : dPhi F x = 0) : IsBoolVertex x :=
  ((s110_claim153_dPhi_eq_zero_iff F x).1 h).1

/-- [Fable] CLAIM 135: sweeping the probe base across the primes at a fixed anchor base, the sum of
    inverse scale factors is exactly `κ(c)` times the sum of the base-`p_r` logarithms of `e` — the
    Shannon capacity weighting of the prime qudit channels. -/
theorem s110_claim135_prime_channel_capacity {K : ℕ} (p : Fin K → ℝ) (c : ℝ) :
    ∑ r : Fin K, (dbScale (p r) c)⁻¹ = dbKappa c * ∑ r : Fin K, dbLam (p r) (Real.exp 1) := by
  rw [Finset.mul_sum, s110_dbKappa_eq]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [s110_dbScale_eq, inv_div, s110_dbLam_eq, Real.log_exp, mul_one_div]

/-- [Fable] CLAIM 135, positivity: every prime channel contributes strictly positive capacity. -/
theorem s110_claim135_prime_channel_capacity_pos {K : ℕ} (p : Fin K → ℝ) (c : ℝ)
    (hp : ∀ r, 1 < p r) (hc : 1 < c) (r₀ : Fin K) :
    0 < ∑ r : Fin K, (dbScale (p r) c)⁻¹ := by
  have hpos : ∀ r : Fin K, 0 < (dbScale (p r) c)⁻¹ := by
    intro r
    rw [s110_dbScale_eq, inv_div]
    exact div_pos (Real.log_pos hc) (Real.log_pos (hp r))
  exact Finset.sum_pos (fun r _ => hpos r) ⟨r₀, Finset.mem_univ r₀⟩

/-- [Fable] CLAIM 136, the decidable contrast with Hilbert's 10th: the BOUNDED quadratic
    Diophantine problem is a finite search (MRDP undecidability is a cited classical result and is
    not formalised here; what is formalised is exactly the bounded statement the sheet relies on). -/
theorem s110_claim136_bounded_quadratic_finite_search (a bb g : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ bb) :
    (∃ x y : ℕ, a * x ^ 2 + bb * y = g) ↔
      ∃ x ∈ Finset.range (g + 1), ∃ y ∈ Finset.range (g + 1), a * x ^ 2 + bb * y = g := by
  constructor
  · rintro ⟨x, y, hxy⟩
    have hax : a * x ^ 2 ≤ g := by rw [← hxy]; exact Nat.le_add_right _ _
    have hby : bb * y ≤ g := by rw [← hxy]; exact Nat.le_add_left _ _
    have hx2 : x ≤ x ^ 2 := Nat.le_self_pow (by norm_num) x
    have hxa : x ^ 2 ≤ a * x ^ 2 := Nat.le_mul_of_pos_left _ ha
    have hy1 : y ≤ bb * y := Nat.le_mul_of_pos_left _ hb
    exact ⟨x, Finset.mem_range.2 (Nat.lt_succ_of_le (le_trans (le_trans hx2 hxa) hax)),
      y, Finset.mem_range.2 (Nat.lt_succ_of_le (le_trans hy1 hby)), hxy⟩
  · rintro ⟨x, -, y, -, hxy⟩
    exact ⟨x, y, hxy⟩

/-- [Fable] CLAIM 137/155, the Manders–Adleman shape as an EXACT equivalence (the sheet's
    `pnp_dualbase_dioph_thm7` gives only the forward half): the bounded quadratic Diophantine
    equation has a solution in `y` iff the modular square-root condition holds. -/
theorem s110_claim137_manders_adleman_iff (a bb g x : ℕ) :
    (∃ y : ℕ, a * x ^ 2 + bb * y = g) ↔ (a * x ^ 2 ≤ g ∧ bb ∣ (g - a * x ^ 2)) := by
  constructor
  · rintro ⟨y, h⟩
    have hle : a * x ^ 2 ≤ g := by rw [← h]; exact Nat.le_add_right _ _
    refine ⟨hle, ⟨y, ?_⟩⟩
    rw [← h, Nat.add_sub_cancel_left]
  · rintro ⟨hle, ⟨k, hk⟩⟩
    exact ⟨k, by rw [← hk, Nat.add_sub_cancel' hle]⟩

/-- [Fable] CLAIM 104: the 15-prime primorial register fits in one `u64`. -/
theorem s110_claim104_primorial_lt_two_pow_64 :
    (2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 : ℕ) < 2 ^ 64 := by
  norm_num

/-- [Fable] CLAIM 122, the CRT lift: if the quartic Diophantine residue vanishes at all 15 small
    primes then it vanishes modulo the whole primorial — the single-word obstruction test is
    complete for the primorial modulus. -/
theorem s110_claim122_crt_primorial_lift (D : ℕ)
    (h2 : 2 ∣ D) (h3 : 3 ∣ D) (h5 : 5 ∣ D) (h7 : 7 ∣ D) (h11 : 11 ∣ D) (h13 : 13 ∣ D)
    (h17 : 17 ∣ D) (h19 : 19 ∣ D) (h23 : 23 ∣ D) (h29 : 29 ∣ D) (h31 : 31 ∣ D) (h37 : 37 ∣ D)
    (h41 : 41 ∣ D) (h43 : 43 ∣ D) (h47 : 47 ∣ D) :
    (2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 : ℕ) ∣ D := by
  have k1 := Nat.lcm_dvd h43 h47
  have k2 := Nat.lcm_dvd h41 k1
  have k3 := Nat.lcm_dvd h37 k2
  have k4 := Nat.lcm_dvd h31 k3
  have k5 := Nat.lcm_dvd h29 k4
  have k6 := Nat.lcm_dvd h23 k5
  have k7 := Nat.lcm_dvd h19 k6
  have k8 := Nat.lcm_dvd h17 k7
  have k9 := Nat.lcm_dvd h13 k8
  have k10 := Nat.lcm_dvd h11 k9
  have k11 := Nat.lcm_dvd h7 k10
  have k12 := Nat.lcm_dvd h5 k11
  have k13 := Nat.lcm_dvd h3 k12
  have k14 := Nat.lcm_dvd h2 k13
  norm_num at k14 ⊢
  exact k14

/-! ### §110.4  the closed-form variable-base soft-max: CLAIM 133, 143–151, 158, 159

    `V_{b,c}(x) = Λ_{b,c}(Σ_m b^{C̃_m(x)})`.  CLAIM 143's two-parameter deformation collapses onto
    the one-parameter log-sum-exp in the probe base `b`; the sandwich, the Gibbs normalisation, the
    gradient (a real chain-rule theorem, not a definition) and the covariance Hessian bound follow. -/

/-- [Fable] CLAIM 133, variable-base log-sum-exp (tropical) addition. -/
def dbOplus (b X Y : ℝ) : ℝ := dbLam b (b ^ X + b ^ Y)

/-- [Fable] CLAIM 143, the sheet's two-parameter deformed addition `⊕_{b,c}`. -/
def dbOplusGen (b c X Y : ℝ) : ℝ :=
  (dbKappa c * dbScale b c)⁻¹ *
    dbUniv b c (Real.exp (dbKappa c * dbScale b c * X) + Real.exp (dbKappa c * dbScale b c * Y))

/-- [Fable] CLAIM 148, the Variable-Base Soft-Max potential, as a functional of the clause-energy
    vector (this is exactly the shape §109 forbids from certifying descent). -/
def dbSoftMax {M : ℕ} (b : ℝ) (E : Fin M → ℝ) : ℝ := dbLam b (∑ m : Fin M, b ^ E m)

/-- [Fable] CLAIM 150, the Gibbs/Boltzmann weight generated by the probe base itself. -/
def dbGibbs {M : ℕ} (b : ℝ) (E : Fin M → ℝ) (m : Fin M) : ℝ := b ^ E m / ∑ k : Fin M, b ^ E k

theorem s110_dbZ_pos {M : ℕ} {b : ℝ} (hb : 0 < b) (E : Fin (M + 1) → ℝ) :
    0 < ∑ k : Fin (M + 1), b ^ E k :=
  Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos hb _) Finset.univ_nonempty

/-- [Fable] CLAIM 143, COLLAPSE: the two-parameter deformed addition is independent of the anchor
    base `c` — it is exactly the base-`b` log-sum-exp of CLAIM 133.  The "2D manifold" of CLAIM 131
    therefore has a one-dimensional orbit space for every object the sheet builds from it. -/
theorem s110_claim143_oplus_collapse {b c : ℝ} (hb : 1 < b) (hc : 1 < c) (X Y : ℝ) :
    dbOplusGen b c X Y = dbOplus b X Y := by
  have hblog : Real.log b ≠ 0 := ne_of_gt (Real.log_pos hb)
  have hclog : Real.log c ≠ 0 := ne_of_gt (Real.log_pos hc)
  have hb0 : (0:ℝ) < b := by linarith
  have hks : dbKappa c * dbScale b c = Real.log b := s110_kappa_scale b hclog
  have hrx : ∀ Z : ℝ, Real.exp (Real.log b * Z) = b ^ Z := fun Z => by
    rw [Real.rpow_def_of_pos hb0]
  unfold dbOplusGen dbOplus
  rw [hks, hrx, hrx, s110_claim002_dbUniv_normal_form _ hblog hclog, s110_dbKappa_eq,
    s110_dbLam_eq, s110_dbLam_eq]
  field_simp

/-- [Fable] CLAIM 133, exact carry identity:
    `X ⊕_b Y = max(X,Y) + Λ_{b,c}(1 + b^{-|X−Y|})`. -/
theorem s110_claim133_oplus_identity {b : ℝ} (hb : 1 < b) (X Y : ℝ) :
    dbOplus b X Y = max X Y + dbLam b (1 + b ^ (-|X - Y|)) := by
  have hb0 : (0:ℝ) < b := by linarith
  rcases le_total Y X with h | h
  · have hmax : max X Y = X := max_eq_left h
    have habs : |X - Y| = X - Y := abs_of_nonneg (by linarith)
    have hpos : (0:ℝ) < 1 + b ^ (-(X - Y)) := by
      have := Real.rpow_pos_of_pos hb0 (-(X - Y)); linarith
    have hprod : b ^ X * b ^ (-(X - Y)) = b ^ Y := by
      rw [← Real.rpow_add hb0]; congr 1; ring
    have hsum : b ^ X + b ^ Y = b ^ X * (1 + b ^ (-(X - Y))) := by
      rw [mul_add, mul_one, hprod]
    rw [hmax, habs, dbOplus, hsum]
    unfold dbLam
    rw [Real.logb_mul (ne_of_gt (Real.rpow_pos_of_pos hb0 X)) (ne_of_gt hpos),
      show Real.logb b (b ^ X) = X from s110_dbLam_rpow_self hb X]
  · have hmax : max X Y = Y := max_eq_right h
    have habs : |X - Y| = -(X - Y) := abs_of_nonpos (by linarith)
    have hpos : (0:ℝ) < 1 + b ^ (-(-(X - Y))) := by
      have := Real.rpow_pos_of_pos hb0 (-(-(X - Y))); linarith
    have hprod : b ^ Y * b ^ (-(-(X - Y))) = b ^ X := by
      rw [← Real.rpow_add hb0]; congr 1; ring
    have hsum : b ^ X + b ^ Y = b ^ Y * (1 + b ^ (-(-(X - Y)))) := by
      rw [mul_add, mul_one, hprod]; ring
    rw [hmax, habs, dbOplus, hsum]
    unfold dbLam
    rw [Real.logb_mul (ne_of_gt (Real.rpow_pos_of_pos hb0 Y)) (ne_of_gt hpos),
      show Real.logb b (b ^ Y) = Y from s110_dbLam_rpow_self hb Y]

/-- [Fable] CLAIM 144, exact sandwich: `max(X,Y) ≤ X ⊕_b Y ≤ max(X,Y) + Λ_{b,c}(2)`. -/
theorem s110_claim144_sandwich {b : ℝ} (hb : 1 < b) (X Y : ℝ) :
    max X Y ≤ dbOplus b X Y ∧ dbOplus b X Y ≤ max X Y + dbLam b 2 := by
  have hb0 : (0:ℝ) < b := by linarith
  have hr : (0:ℝ) < b ^ (-|X - Y|) := Real.rpow_pos_of_pos hb0 _
  have hr1 : b ^ (-|X - Y|) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt hb) (neg_nonpos.mpr (abs_nonneg _))
  have h0 : (0:ℝ) ≤ dbLam b (1 + b ^ (-|X - Y|)) := by
    have hmono := s110_dbLam_le_dbLam hb (by norm_num : (0:ℝ) < 1)
      (by linarith : (1:ℝ) ≤ 1 + b ^ (-|X - Y|))
    have hz : dbLam b 1 = 0 := by rw [dbLam, Real.logb_one]
    linarith [hz ▸ hmono]
  have h2 : dbLam b (1 + b ^ (-|X - Y|)) ≤ dbLam b 2 :=
    s110_dbLam_le_dbLam hb (by linarith) (by linarith)
  rw [s110_claim133_oplus_identity hb]
  exact ⟨by linarith, by linarith⟩

/-- [Fable] CLAIM 145: at the binary probe base the carry defect is exactly one bit. -/
theorem s110_claim145_binary_carry (X : ℝ) : dbOplus 2 X X = X + 1 := by
  have h : (2:ℝ) ^ X + (2:ℝ) ^ X = (2:ℝ) ^ (X + 1) := by
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one]; ring
  rw [dbOplus, h]
  exact s110_dbLam_rpow_self (by norm_num) (X + 1)

/-- [Fable] CLAIM 146, infinite form: the carry defect `Λ_{b,c}(2) = 1/log_2 b` tends to `0` as the
    probe base runs to infinity — for ALL bases, not a finite range. -/
theorem s110_claim146_carry_defect_tendsto_zero :
    Filter.Tendsto (fun b : ℝ => dbLam b 2) Filter.atTop (nhds 0) := by
  have hfun : (fun b : ℝ => dbLam b 2) = fun b : ℝ => Real.log 2 / Real.log b := by
    funext b; rw [s110_dbLam_eq]
  rw [hfun]
  exact Filter.Tendsto.div_atTop tendsto_const_nhds Real.tendsto_log_atTop

/-- [Fable] CLAIM 146, quantitative form: at probe base `b > 2^{8M}` the total carry defect over an
    `M`-clause energy sum is strictly inside the `1/8` sign-bit rounding basin. -/
theorem s110_claim146_defect_below_eighth (M : ℕ) (hM : 1 ≤ M) {b : ℝ}
    (hb : (2:ℝ) ^ ((8:ℝ) * (M:ℝ)) < b) : (M:ℝ) * dbLam b 2 < 1 / 8 := by
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h2pos : (0:ℝ) < (2:ℝ) ^ ((8:ℝ) * (M:ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hM1 : (1:ℝ) ≤ (M:ℝ) := by exact_mod_cast hM
  have hlogb : (8:ℝ) * (M:ℝ) * Real.log 2 < Real.log b := by
    have h := Real.log_lt_log h2pos hb
    rwa [Real.log_rpow (by norm_num : (0:ℝ) < 2)] at h
  have hLpos : (0:ℝ) < Real.log b := by nlinarith
  have h8 : 8 * ((M:ℝ) * Real.log 2) < Real.log b := by nlinarith
  have hinv : (0:ℝ) < (Real.log b)⁻¹ := inv_pos.mpr hLpos
  have hstep := mul_lt_mul_of_pos_right h8 hinv
  rw [mul_inv_cancel₀ (ne_of_gt hLpos)] at hstep
  have hx : (M:ℝ) * dbLam b 2 = (M:ℝ) * Real.log 2 * (Real.log b)⁻¹ := by
    rw [s110_dbLam_eq, div_eq_mul_inv]; ring
  rw [hx]
  nlinarith [hstep]

/-- [Fable] CLAIM 150/158: the probe base generates a genuine probability vector — the weights are
    non-negative and sum to `1` identically, with NO auxiliary memory ODE. -/
theorem s110_claim150_gibbs_sum_one {M : ℕ} {b : ℝ} (hb : 0 < b) (E : Fin (M + 1) → ℝ) :
    ∑ m : Fin (M + 1), dbGibbs b E m = 1 := by
  unfold dbGibbs
  rw [← Finset.sum_div, div_self (ne_of_gt (s110_dbZ_pos hb E))]

theorem s110_claim158_gibbs_nonneg {M : ℕ} {b : ℝ} (hb : 0 < b) (E : Fin (M + 1) → ℝ)
    (m : Fin (M + 1)) : 0 ≤ dbGibbs b E m :=
  le_of_lt (div_pos (Real.rpow_pos_of_pos hb _) (s110_dbZ_pos hb E))

/-- [Fable] CLAIM 158, the `O(1)` gradient bound: a convex combination of per-clause gradients of
    size `≤ 1/2` is itself of size `≤ 1/2`, independently of `M`, `N` and the probe base. -/
theorem s110_claim158_convex_combination_bound {M : ℕ} (a g : Fin M → ℝ)
    (ha0 : ∀ m, 0 ≤ a m) (ha1 : ∑ m : Fin M, a m = 1) (hg : ∀ m, |g m| ≤ 1 / 2) :
    |∑ m : Fin M, a m * g m| ≤ 1 / 2 := by
  calc |∑ m : Fin M, a m * g m| ≤ ∑ m : Fin M, |a m * g m| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ m : Fin M, a m * |g m| :=
        Finset.sum_congr rfl fun m _ => by rw [abs_mul, abs_of_nonneg (ha0 m)]
    _ ≤ ∑ m : Fin M, a m * (1 / 2) :=
        Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hg m) (ha0 m)
    _ = 1 / 2 := by rw [← Finset.sum_mul, ha1, one_mul]

/-- [Fable] CLAIM 147, the `M`-term tropical sandwich (the sheet's `pnp_dualbase_dioph_thm3` in its
    concrete form): the soft-max is squeezed between the true maximum and the maximum plus
    `Λ_{b,c}(M)`. -/
theorem s110_claim147_softmax_sandwich {M : ℕ} {b : ℝ} (hb : 1 < b) (E : Fin (M + 1) → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty E ≤ dbSoftMax b E ∧
      dbSoftMax b E ≤ Finset.univ.sup' Finset.univ_nonempty E + dbLam b ((M:ℝ) + 1) := by
  have hb0 : (0:ℝ) < b := by linarith
  have hZpos := s110_dbZ_pos hb0 E
  obtain ⟨m₀, -, hm₀⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty) E
  have hlow : b ^ (Finset.univ.sup' Finset.univ_nonempty E) ≤ ∑ k : Fin (M + 1), b ^ E k := by
    rw [hm₀]
    exact Finset.single_le_sum (fun k _ => le_of_lt (Real.rpow_pos_of_pos hb0 _))
      (Finset.mem_univ m₀)
  have hhigh : (∑ k : Fin (M + 1), b ^ E k)
      ≤ ((M:ℝ) + 1) * b ^ (Finset.univ.sup' Finset.univ_nonempty E) := by
    calc (∑ k : Fin (M + 1), b ^ E k)
        ≤ ∑ _k : Fin (M + 1), b ^ (Finset.univ.sup' Finset.univ_nonempty E) :=
          Finset.sum_le_sum fun k _ => Real.rpow_le_rpow_of_exponent_le (le_of_lt hb)
            (Finset.le_sup' E (Finset.mem_univ k))
      _ = ((M:ℝ) + 1) * b ^ (Finset.univ.sup' Finset.univ_nonempty E) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  refine ⟨?_, ?_⟩
  · have h := s110_dbLam_le_dbLam hb (Real.rpow_pos_of_pos hb0 _) hlow
    rwa [s110_dbLam_rpow_self hb] at h
  · have h := s110_dbLam_le_dbLam hb hZpos hhigh
    have hsplit : dbLam b (((M:ℝ) + 1) * b ^ (Finset.univ.sup' Finset.univ_nonempty E))
        = dbLam b ((M:ℝ) + 1) + Finset.univ.sup' Finset.univ_nonempty E := by
      unfold dbLam
      rw [Real.logb_mul (by positivity) (ne_of_gt (Real.rpow_pos_of_pos hb0 _)),
        show Real.logb b (b ^ (Finset.univ.sup' Finset.univ_nonempty E))
          = Finset.univ.sup' Finset.univ_nonempty E from s110_dbLam_rpow_self hb _]
    rw [hsplit] at h
    unfold dbSoftMax
    linarith

/-- [Fable] CLAIM 149, the gradient law as a REAL chain-rule theorem: the derivative of the
    closed-form soft-max is the Gibbs-weighted average of the clause derivatives — no auxiliary
    memory variable appears anywhere. -/
theorem s110_claim149_softmax_gradient {M : ℕ} {b : ℝ} (hb : 0 < b) (hblog : Real.log b ≠ 0)
    (E : Fin (M + 1) → ℝ → ℝ) (E' : Fin (M + 1) → ℝ) (t : ℝ)
    (hE : ∀ m, HasDerivAt (E m) (E' m) t) :
    HasDerivAt (fun s => dbSoftMax b (fun m => E m s))
      (∑ m : Fin (M + 1), dbGibbs b (fun m => E m t) m * E' m) t := by
  have hZ : 0 < ∑ k : Fin (M + 1), b ^ E k t := s110_dbZ_pos hb _
  have hZ' : (∑ k : Fin (M + 1), b ^ E k t) ≠ 0 := ne_of_gt hZ
  have hterm : ∀ m : Fin (M + 1), HasDerivAt (fun s => b ^ E m s)
      (Real.exp (Real.log b * E m t) * (Real.log b * E' m)) t := by
    intro m
    have h1 : HasDerivAt (fun s => Real.log b * E m s) (Real.log b * E' m) t :=
      (hE m).const_mul _
    have h2 := h1.exp
    have hfun : (fun s => b ^ E m s) = fun s => Real.exp (Real.log b * E m s) := by
      funext s; rw [Real.rpow_def_of_pos hb]
    rw [hfun]
    exact h2
  have hfeq : (fun s => ∑ m : Fin (M + 1), b ^ E m s)
      = ∑ m : Fin (M + 1), (fun s => b ^ E m s) := by
    funext s; rw [Finset.sum_apply]
  have hsum : HasDerivAt (fun s => ∑ m : Fin (M + 1), b ^ E m s)
      (∑ m : Fin (M + 1), Real.exp (Real.log b * E m t) * (Real.log b * E' m)) t := by
    rw [hfeq]
    exact HasDerivAt.sum fun m _ => hterm m
  have hlog := hsum.log hZ'
  have hdiv := hlog.div_const (Real.log b)
  have hfun2 : (fun s => dbSoftMax b (fun m => E m s))
      = fun s => Real.log (∑ m : Fin (M + 1), b ^ E m s) / Real.log b := by
    funext s; rw [dbSoftMax, s110_dbLam_eq]
  rw [hfun2]
  convert hdiv using 1
  unfold dbGibbs
  rw [div_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Real.rpow_def_of_pos hb]
  field_simp

/-- [Fable] CLAIM 151 (lower half): the most violated clause always carries at least `1/M` of the
    total Gibbs weight, at every probe base. -/
theorem s110_claim151_gibbs_max_ge {M : ℕ} {b : ℝ} (hb : 1 < b) (E : Fin (M + 1) → ℝ)
    (j : Fin (M + 1)) (hj : ∀ k, E k ≤ E j) : 1 ≤ ((M:ℝ) + 1) * dbGibbs b E j := by
  have hb0 : (0:ℝ) < b := by linarith
  have hZ := s110_dbZ_pos hb0 E
  have hle : (∑ k : Fin (M + 1), b ^ E k) ≤ ((M:ℝ) + 1) * b ^ E j := by
    calc (∑ k : Fin (M + 1), b ^ E k) ≤ ∑ _k : Fin (M + 1), b ^ E j :=
          Finset.sum_le_sum fun k _ => Real.rpow_le_rpow_of_exponent_le (le_of_lt hb) (hj k)
      _ = ((M:ℝ) + 1) * b ^ E j := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  unfold dbGibbs
  rw [mul_div_assoc', one_le_div hZ]
  exact hle

/-- [Fable] CLAIM 151 (upper half): a clause lagging the maximum by a gap `γ` is suppressed by the
    exact factor `b^{-γ}` — concentration on the most violated clause as `b → ∞`. -/
theorem s110_claim151_gibbs_gap_decay {M : ℕ} {b : ℝ} (hb : 1 < b) (E : Fin (M + 1) → ℝ)
    (j k : Fin (M + 1)) (γ : ℝ) (hk : E k ≤ E j - γ) :
    dbGibbs b E k ≤ b ^ (-γ) * dbGibbs b E j := by
  have hb0 : (0:ℝ) < b := by linarith
  have hZ := s110_dbZ_pos hb0 E
  have hnum : b ^ E k ≤ b ^ (-γ) * b ^ E j := by
    rw [← Real.rpow_add hb0]
    exact Real.rpow_le_rpow_of_exponent_le (le_of_lt hb) (by linarith)
  unfold dbGibbs
  rw [mul_div_assoc', div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hnum (le_of_lt (inv_pos.mpr hZ))

/-! ### §110.5  CLAIM 159: the weighted covariance Hessian bound, and the exact size of the gap
    between an entrywise bound and an operator-norm bound -/

/-- [Fable] weighted variance of a vector against a probability weight. -/
def wVar {M : ℕ} (a u : Fin M → ℝ) : ℝ :=
  (∑ m : Fin M, a m * (u m) ^ 2) - (∑ m : Fin M, a m * u m) ^ 2

/-- [Fable] weighted covariance — the only non-trivial term in the soft-max Hessian. -/
def wCov {M : ℕ} (a u v : Fin M → ℝ) : ℝ :=
  (∑ m : Fin M, a m * u m * v m) - (∑ m : Fin M, a m * u m) * (∑ m : Fin M, a m * v m)

theorem s110_wVar_eq_centered {M : ℕ} (a u : Fin M → ℝ) (ha1 : ∑ m : Fin M, a m = 1) :
    wVar a u = ∑ m : Fin M, a m * (u m - ∑ k : Fin M, a k * u k) ^ 2 := by
  unfold wVar
  have h : (∑ m : Fin M, a m * (u m - ∑ k : Fin M, a k * u k) ^ 2)
      = ∑ m : Fin M, (a m * (u m) ^ 2 - 2 * (∑ k : Fin M, a k * u k) * (a m * u m)
        + (∑ k : Fin M, a k * u k) ^ 2 * a m) := Finset.sum_congr rfl fun m _ => by ring
  have s1 : (∑ m : Fin M, (a m * (u m) ^ 2 - 2 * (∑ k : Fin M, a k * u k) * (a m * u m)
        + (∑ k : Fin M, a k * u k) ^ 2 * a m))
      = ((∑ m : Fin M, a m * (u m) ^ 2)
          - ∑ m : Fin M, 2 * (∑ k : Fin M, a k * u k) * (a m * u m))
        + ∑ m : Fin M, (∑ k : Fin M, a k * u k) ^ 2 * a m := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have s2 : (∑ m : Fin M, 2 * (∑ k : Fin M, a k * u k) * (a m * u m))
      = 2 * (∑ k : Fin M, a k * u k) * ∑ m : Fin M, a m * u m := by
    rw [← Finset.mul_sum]
  have s3 : (∑ m : Fin M, (∑ k : Fin M, a k * u k) ^ 2 * a m)
      = (∑ k : Fin M, a k * u k) ^ 2 * ∑ m : Fin M, a m := by
    rw [← Finset.mul_sum]
  rw [h, s1, s2, s3, ha1]
  ring

theorem s110_wVar_nonneg {M : ℕ} (a u : Fin M → ℝ) (ha0 : ∀ m, 0 ≤ a m)
    (ha1 : ∑ m : Fin M, a m = 1) : 0 ≤ wVar a u := by
  rw [s110_wVar_eq_centered a u ha1]
  exact Finset.sum_nonneg fun m _ => mul_nonneg (ha0 m) (sq_nonneg _)

theorem s110_wVar_le_sum_sq {M : ℕ} (a u : Fin M → ℝ) :
    wVar a u ≤ ∑ m : Fin M, a m * (u m) ^ 2 := by
  unfold wVar
  nlinarith [sq_nonneg (∑ m : Fin M, a m * u m)]

theorem s110_wVar_le_quarter {M : ℕ} (a u : Fin M → ℝ) (ha0 : ∀ m, 0 ≤ a m)
    (ha1 : ∑ m : Fin M, a m = 1) (hu : ∀ m, |u m| ≤ 1 / 2) : wVar a u ≤ 1 / 4 := by
  have h1 : (∑ m : Fin M, a m * (u m) ^ 2) ≤ ∑ m : Fin M, a m * (1 / 4) := by
    refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (ha0 m)
    have h := abs_le.1 (hu m)
    nlinarith [h.1, h.2]
  rw [← Finset.sum_mul, ha1, one_mul] at h1
  exact le_trans (s110_wVar_le_sum_sq a u) h1

theorem s110_wVar_sub {M : ℕ} (a u v : Fin M → ℝ) :
    wVar a (fun m => u m - v m) = wVar a u + wVar a v - 2 * wCov a u v := by
  have h1 : (∑ m : Fin M, a m * (u m - v m) ^ 2)
      = ∑ m : Fin M, (a m * (u m) ^ 2 - 2 * (a m * u m * v m) + a m * (v m) ^ 2) :=
    Finset.sum_congr rfl fun m _ => by ring
  have t1 : (∑ m : Fin M, (a m * (u m) ^ 2 - 2 * (a m * u m * v m) + a m * (v m) ^ 2))
      = ((∑ m : Fin M, a m * (u m) ^ 2) - ∑ m : Fin M, 2 * (a m * u m * v m))
        + ∑ m : Fin M, a m * (v m) ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have t2 : (∑ m : Fin M, 2 * (a m * u m * v m)) = 2 * ∑ m : Fin M, a m * u m * v m := by
    rw [← Finset.mul_sum]
  have h2 : (∑ m : Fin M, a m * (u m - v m))
      = ∑ m : Fin M, (a m * u m - a m * v m) := Finset.sum_congr rfl fun m _ => by ring
  have t3 : (∑ m : Fin M, (a m * u m - a m * v m))
      = (∑ m : Fin M, a m * u m) - ∑ m : Fin M, a m * v m := by
    rw [Finset.sum_sub_distrib]
  unfold wVar wCov
  rw [h1, t1, t2, h2, t3]
  ring

theorem s110_wVar_add {M : ℕ} (a u v : Fin M → ℝ) :
    wVar a (fun m => u m + v m) = wVar a u + wVar a v + 2 * wCov a u v := by
  have h1 : (∑ m : Fin M, a m * (u m + v m) ^ 2)
      = ∑ m : Fin M, (a m * (u m) ^ 2 + 2 * (a m * u m * v m) + a m * (v m) ^ 2) :=
    Finset.sum_congr rfl fun m _ => by ring
  have t1 : (∑ m : Fin M, (a m * (u m) ^ 2 + 2 * (a m * u m * v m) + a m * (v m) ^ 2))
      = ((∑ m : Fin M, a m * (u m) ^ 2) + ∑ m : Fin M, 2 * (a m * u m * v m))
        + ∑ m : Fin M, a m * (v m) ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have t2 : (∑ m : Fin M, 2 * (a m * u m * v m)) = 2 * ∑ m : Fin M, a m * u m * v m := by
    rw [← Finset.mul_sum]
  have h2 : (∑ m : Fin M, a m * (u m + v m))
      = ∑ m : Fin M, (a m * u m + a m * v m) := Finset.sum_congr rfl fun m _ => by ring
  have t3 : (∑ m : Fin M, (a m * u m + a m * v m))
      = (∑ m : Fin M, a m * u m) + ∑ m : Fin M, a m * v m := by
    rw [Finset.sum_add_distrib]
  unfold wVar wCov
  rw [h1, t1, t2, h2, t3]
  ring

/-- [Fable] CLAIM 159, the covariance core: `|Cov_a(u,v)| ≤ (Var_a u + Var_a v)/2`, by the
    non-negativity of the variance of `u ∓ v`.  (Pointwise AM–GM, no Cauchy–Schwarz needed.) -/
theorem s110_claim159_cov_abs_le {M : ℕ} (a u v : Fin M → ℝ) (ha0 : ∀ m, 0 ≤ a m)
    (ha1 : ∑ m : Fin M, a m = 1) : |wCov a u v| ≤ (wVar a u + wVar a v) / 2 := by
  have h1 : 0 ≤ wVar a (fun m => u m - v m) := s110_wVar_nonneg _ _ ha0 ha1
  have h2 : 0 ≤ wVar a (fun m => u m + v m) := s110_wVar_nonneg _ _ ha0 ha1
  rw [s110_wVar_sub] at h1
  rw [s110_wVar_add] at h2
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- [Fable] CLAIM 159: with every clause gradient bounded by `1/2`, the weighted covariance is
    bounded by `1/4`, uniformly in `M`, `N` and the probe base. -/
theorem s110_claim159_cov_le_quarter {M : ℕ} (a u v : Fin M → ℝ) (ha0 : ∀ m, 0 ≤ a m)
    (ha1 : ∑ m : Fin M, a m = 1) (hu : ∀ m, |u m| ≤ 1 / 2) (hv : ∀ m, |v m| ≤ 1 / 2) :
    |wCov a u v| ≤ 1 / 4 := by
  have h1 := s110_claim159_cov_abs_le a u v ha0 ha1
  have h2 := s110_wVar_le_quarter a u ha0 ha1 hu
  have h3 := s110_wVar_le_quarter a v ha0 ha1 hv
  linarith

/-- [Fable] CLAIM 159, the entrywise Hessian bound exactly as the sheet writes it:
    `|∂²V| ≤ 3/4 + κ(c)·S(b,c)/4`, which at `S(b,c) = 8·log_c M` is `3/4 + 2·log_c M = O(log_c M)`. -/
theorem s110_claim159_entrywise_hessian_bound {M : ℕ} (a u v : Fin M → ℝ) (H β : ℝ)
    (ha0 : ∀ m, 0 ≤ a m) (ha1 : ∑ m : Fin M, a m = 1) (hu : ∀ m, |u m| ≤ 1 / 2)
    (hv : ∀ m, |v m| ≤ 1 / 2) (hβ : 0 ≤ β) (hH : |H| ≤ 3 / 4) :
    |H + β * wCov a u v| ≤ 3 / 4 + β / 4 := by
  have hc := abs_le.1 (s110_claim159_cov_le_quarter a u v ha0 ha1 hu hv)
  have hh := abs_le.1 hH
  rw [abs_le]
  constructor <;> nlinarith [hh.1, hh.2, hc.1, hc.2]

/-- [Fable] CLAIM 159, the honest gap, PROVED rather than flagged: an entrywise bound of `1/4` does
    NOT bound the operator norm.  The all-`1/4` matrix has Rayleigh quotient exactly `N/4` at the
    all-ones vector, for every `N` — so the sheet's `O(log_c M)` stiffness is established for the
    entries and costs an extra factor `N` in the operator norm. -/
theorem s110_claim159_entrywise_bound_does_not_bound_operator_norm (N : ℕ) :
    (∑ _i : Fin N, ∑ _j : Fin N, (1 / 4 : ℝ)) = ((N:ℝ) / 4) * ∑ _i : Fin N, (1:ℝ) := by
  have h1 : ∀ x : ℝ, (∑ _i : Fin N, x) = (N:ℝ) * x := by
    intro x
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h1 (1 / 4 : ℝ), h1 ((N:ℝ) * (1 / 4 : ℝ)), h1 (1:ℝ)]
  ring

/-! ### §110.6  CLAIM 105, 134, 156, 157: what the energy landscape actually is -/

/-- [Fable] CLAIM 105, soundness of the `L_∞` criterion: the maximum clause energy dipping below
    `1/8` anywhere in the box already decides satisfiability. -/
theorem s110_claim105_sup_criterion_decides {n m : ℕ} (F : Formula3 n m) {x : Fin n → ℝ} {δ : ℝ}
    (hδ : δ < 1 / 8) (hE : ∀ j, F.toSystem.clauseEnergy x j ≤ δ) : F.satisfiable :=
  (F.satisfiable_iff_vertex).2 ⟨signVertex x, signVertex_isBoolVertex x,
    claim019_low_energy_point_decodes_to_solution F.toSystem F.toSystem_wellFormed x hδ hE⟩

/-- [Fable] CLAIM 105, strictness: the `L_∞` criterion is strictly weaker than the `L_1` criterion —
    there are points where every clause energy is below `1/8` while the SUM is not. -/
theorem s110_claim105_sup_strictly_weaker_than_sum :
    ∃ (n m : ℕ) (F : Formula3 n m) (x : Fin n → ℝ),
      (∀ j, F.toSystem.clauseEnergy x j < 1 / 8) ∧ ¬ (F.toSystem.totalEnergy x < 1 / 8) := by
  refine ⟨3, 2, fun _ => (id, fun _ => false), fun i => if i = 0 then (1 / 2 : ℝ) else 0, ?_, ?_⟩
  · intro j
    norm_num [ClauseSystem.clauseEnergy, Formula3.toSystem, literalDefect, Fin.prod_univ_three]
  · norm_num [ClauseSystem.totalEnergy, ClauseSystem.clauseEnergy, Formula3.toSystem,
      literalDefect, Fin.prod_univ_three, Fin.sum_univ_two]

/-- [Fable] CLAIM 134, the `b → ∞` endpoint still decides 3-SAT: the tropical `L_∞` objective dips
    below `1/8` in the box exactly when the formula is satisfiable.  So the homotopy's endpoint is
    NOT an easier problem — "tropical LP in P" at `b = ∞` is equivalent to `P = NP`. -/
theorem s110_claim134_tropical_objective_decides {n m : ℕ} (F : Formula3 n m) :
    F.satisfiable ↔ ∃ (x : Fin n → ℝ) (δ : ℝ), (∀ i, InBox (x i)) ∧ δ < 1 / 8 ∧
      ∀ j, F.toSystem.clauseEnergy x j ≤ δ := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨spinOf a, 0, fun i => ?_, by norm_num, fun j => ?_⟩
    · unfold spinOf; split_ifs <;> constructor <;> norm_num
    · have hz : F.toSystem.clauseEnergy (spinOf a) j = 0 :=
        (claim019_clause_energy_zero_iff_sat _ _ _).2 ((F.clauseSat_spinOf_iff a j).2 (ha j))
      linarith
  · rintro ⟨x, δ, -, hδ, hE⟩
    exact s110_claim105_sup_criterion_decides F hδ hE

/-- [Fable] CLAIM 134, REFUTED as a convexity claim: the `b → ∞` tropical objective is NOT convex on
    the box, already for ONE clause.  A "tropical convex polytope LP" is therefore not what the
    limit produces, and no LP-in-P conclusion follows from the homotopy. -/
theorem s110_claim134_tropical_objective_not_convex :
    ∃ (F : Formula3 3 1) (u v : Fin 3 → ℝ), (∀ i, InBox (u i)) ∧ (∀ i, InBox (v i)) ∧
      (F.toSystem.clauseEnergy u 0 + F.toSystem.clauseEnergy v 0) / 2
        < F.toSystem.clauseEnergy (fun i => (u i + v i) / 2) 0 := by
  refine ⟨fun _ => (id, fun _ => false), fun i => if i = 2 then (1:ℝ) else -1,
    fun i => if i = 0 then (1:ℝ) else -1, ?_, ?_, ?_⟩
  · intro i; dsimp only; split_ifs <;> constructor <;> norm_num
  · intro i; dsimp only; split_ifs <;> constructor <;> norm_num
  · norm_num [ClauseSystem.clauseEnergy, Formula3.toSystem, literalDefect, Fin.prod_univ_three]

/-- [Fable] CLAIM 156, the Baker–Gill–Solovay escape made precise: the clause energy is NOT a
    functional of the Boolean function the formula computes.  Two formulas with identical satisfying
    sets carry different energies, so the potential reads syntax that a truth-table oracle hides. -/
theorem s110_claim156_energy_not_a_truth_table_functional :
    ∃ (F G : Formula3 2 1), (∀ a : Fin 2 → Bool, F.satBy a ↔ G.satBy a) ∧
      ∃ x : Fin 2 → ℝ, F.toSystem.clauseEnergy x 0 ≠ G.toSystem.clauseEnergy x 0 := by
  refine ⟨fun _ => (fun k => if k = 2 then 1 else 0, fun _ => false),
    fun _ => (fun k => if k = 0 then 0 else 1, fun _ => false), ?_,
    fun i => if i = 0 then (0:ℝ) else -1, ?_⟩
  · have h : ∀ a : Fin 2 → Bool,
        (∃ k : Fin 3, a (if k = 2 then 1 else 0) = !false) ↔
        (∃ k : Fin 3, a (if k = 0 then 0 else 1) = !false) := by decide
    intro a
    simpa [Formula3.satBy, Clause3.holds] using h a
  · norm_num [ClauseSystem.clauseEnergy, Formula3.toSystem, literalDefect, Fin.prod_univ_three]

/-- [Fable] CLAIM 157, the width-`N` Grover clause: its energy at the centroid is exactly `2^{-N}`. -/
def wideEnergy (N : ℕ) (x : Fin N → ℝ) : ℝ := ∏ i : Fin N, literalDefect 1 (x i)

/-- [Fable] a one-coordinate probe of the centroid. -/
def wideProbe (N : ℕ) (i : Fin N) (t : ℝ) : Fin N → ℝ := fun j => if j = i then t else 0

theorem s110_claim157_wide_center (N : ℕ) : wideEnergy N (fun _ => 0) = (1 / 2 : ℝ) ^ N := by
  unfold wideEnergy
  rw [Finset.prod_congr rfl (fun i _ => by norm_num [literalDefect] :
    ∀ i ∈ (Finset.univ : Finset (Fin N)), literalDefect 1 ((fun _ => (0:ℝ)) i) = 1 / 2),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- [Fable] CLAIM 157, EXACT one-coordinate swing of the width-`N` clause at the centroid:
    `2^{-(N-1)}`, so the per-coordinate gradient is exactly `2^{-N}` — exponentially flat. -/
theorem s110_claim157_wide_swing (N : ℕ) (i : Fin N) :
    wideEnergy N (wideProbe N i (-1)) - wideEnergy N (wideProbe N i 1) = (1 / 2 : ℝ) ^ (N - 1) := by
  classical
  have hsplit : ∀ t : ℝ, wideEnergy N (wideProbe N i t)
      = literalDefect 1 t * ∏ _j ∈ Finset.univ.erase i, (1 / 2 : ℝ) := by
    intro t
    unfold wideEnergy
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp [wideProbe]
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      simp [wideProbe, hne, literalDefect]
  rw [hsplit, hsplit, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]
  unfold literalDefect
  norm_num

theorem s110_claim157_width_three_beats_width_N (N : ℕ) (hN : 4 ≤ N) :
    (1 / 2 : ℝ) ^ N < (1 / 2 : ℝ) ^ 3 ∧ ((1 / 2 : ℝ) ^ 3 = 1 / 8) := by
  refine ⟨pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega), by norm_num⟩

/-! ### §110.7  CLAIM 160–164: parity, the Zhegalkin lift, and the blueprint -/

/-- [Fable] CLAIM 160: the 3-XOR parity constraint is EXACTLY the conjunction of its four 3-CNF
    clauses — the collapse `4 nonlinear clauses ↦ 1 linear GF(2) row` is an equivalence. -/
theorem s110_claim160_xor3_cnf_equiv (a b c : Bool) :
    (xor (xor a b) c = true) ↔
      ((a || b || c) = true ∧ (a || !b || !c) = true ∧ (!a || b || !c) = true ∧
        (!a || !b || c) = true) := by
  decide +revert

/-- [Fable] CLAIM 163: the same constraint as a single `GF(2)` row — this is the row Construct 2
    eliminates on and that real-valued SoS relaxations cannot see. -/
theorem s110_claim163_xor3_gf2_row (a b c : Bool) :
    ((if a then (1 : ZMod 2) else 0) + (if b then 1 else 0) + (if c then 1 else 0) = 1)
      ↔ xor (xor a b) c = true := by
  decide +revert

/-- [Fable] CLAIM 161: the characteristic-`0` Zhegalkin lift is faithful — on `{0,1}` inputs the
    cubic `1 - ∏(1 - y_k)` is exactly the Boolean OR, realised as a maximum. -/
theorem s110_claim161_zhegalkin_lift (y : Fin 3 → ℝ) (hy : ∀ k, y k = 0 ∨ y k = 1) :
    1 - ∏ k : Fin 3, (1 - y k) = max (max (y 0) (y 1)) (y 2) := by
  rcases hy 0 with h0 | h0 <;> rcases hy 1 with h1 | h1 <;> rcases hy 2 with h2 | h2 <;>
    rw [Fin.prod_univ_three, h0, h1, h2] <;> norm_num

/-- [Fable] CLAIM 162: a uniformly polynomial epoch count composes to a polynomial total cost —
    the arithmetic half of Williams' Algorithmic Method hypothesis. -/
theorem s110_claim162_bounded_epochs_poly (Nn c d K : ℕ) (hK : K ≤ Nn ^ c) :
    K * Nn ^ d ≤ Nn ^ (c + d) := by
  rw [pow_add]
  exact Nat.mul_le_mul_right _ hK

/-- [Fable] CLAIM 164: the hardware blueprint is a one-to-one copy of the clause list, so its wiring
    cost is linear in `N` whenever the clause density is bounded. -/
theorem s110_claim164_wiring_linear (Nn Mc : ℕ) (hM : Mc ≤ 5 * Nn) : 3 * Mc ≤ 15 * Nn := by
  omega

/-! ### §110.8  the capstone: the Layer-39 programme meets the §106–§109 trap

    Every object Sheet 004 introduces to replace the `M` auxiliary memory ODEs — the soft-max
    potential `V_{b,c}`, its Gibbs weights `a_m(x;b,c)`, and the `b → ∞` tropical maximum — is a
    FUNCTIONAL OF THE CLAUSE-ENERGY VECTOR.  §109 proved that no such functional can certify
    descent on `capTrap G`.  Instantiating it settles the programme before it starts. -/

/-- [Fable] the clause index set of `capTrap G` is nonempty. -/
theorem capIdxNonempty (G : ℕ) : (Finset.univ : Finset (Fin (1 + 3 * (G + 1)))).Nonempty :=
  ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

/-- [Fable] CAPSTONE 1 (CLAIM 147/148 meets §109): at every point of the Hamming ball of radius 3
    around the trap vertex, the Variable-Base Soft-Max potential is either EXACTLY unchanged, or the
    unweighted energy has strictly risen.  The potential is blind at the trap, for every probe base
    `b` — including the sheet's `b = M^8` and the whole `b → ∞` limit. -/
theorem s110_capstone_softmax_blind_at_cap_trap (G : ℕ) (hG : 3 ≤ G) (b : ℝ)
    (bpt : Fin (3 + 2 * (G + 1)) → Bool) (hcard : (trueSet bpt).card ≤ 3) :
    dbSoftMax b (fun j => (capTrap G).toSystem.clauseEnergy (spinOf bpt) j)
        = dbSoftMax b (fun j => (capTrap G).toSystem.clauseEnergy (spinOf (fun _ => false)) j)
      ∨ (capTrap G).toSystem.totalEnergy (spinOf (fun _ => false))
          < (capTrap G).toSystem.totalEnergy (spinOf bpt) :=
  capTrap_no_clause_energy_certificate G hG (dbSoftMax b) bpt hcard

/-- [Fable] CAPSTONE 2 (CLAIM 150 meets §109): the Gibbs weight vector that the probe base is
    supposed to generate "for free" is itself blind at the trap, component by component.  The
    zero-memory reformulation buys exactly nothing there. -/
theorem s110_capstone_gibbs_weights_blind_at_cap_trap (G : ℕ) (hG : 3 ≤ G) (b : ℝ)
    (bpt : Fin (3 + 2 * (G + 1)) → Bool) (hcard : (trueSet bpt).card ≤ 3)
    (m₀ : Fin (1 + 3 * (G + 1))) :
    dbGibbs b (fun j => (capTrap G).toSystem.clauseEnergy (spinOf bpt) j) m₀
        = dbGibbs b (fun j => (capTrap G).toSystem.clauseEnergy (spinOf (fun _ => false)) j) m₀
      ∨ (capTrap G).toSystem.totalEnergy (spinOf (fun _ => false))
          < (capTrap G).toSystem.totalEnergy (spinOf bpt) :=
  capTrap_no_clause_energy_certificate G hG (fun E => dbGibbs b E m₀) bpt hcard

/-- [Fable] CAPSTONE 3 (CLAIM 134's `b → ∞` endpoint meets §109): the tropical maximum itself is
    blind at the trap.  Taking the limit of the homotopy does not open an escape. -/
theorem s110_capstone_tropical_blind_at_cap_trap (G : ℕ) (hG : 3 ≤ G)
    (bpt : Fin (3 + 2 * (G + 1)) → Bool) (hcard : (trueSet bpt).card ≤ 3) :
    Finset.univ.sup' (capIdxNonempty G)
          (fun j => (capTrap G).toSystem.clauseEnergy (spinOf bpt) j)
        = Finset.univ.sup' (capIdxNonempty G)
          (fun j => (capTrap G).toSystem.clauseEnergy (spinOf (fun _ => false)) j)
      ∨ (capTrap G).toSystem.totalEnergy (spinOf (fun _ => false))
          < (capTrap G).toSystem.totalEnergy (spinOf bpt) :=
  capTrap_no_clause_energy_certificate G hG
    (fun E => Finset.univ.sup' (capIdxNonempty G) E) bpt hcard

/-- [Fable] CAPSTONE 4: the universal form.  For EVERY probe base `b` there is a satisfiable
    formula, at a vertex of energy `≥ 1`, on which no 3-flip move that does not raise the unweighted
    energy changes the Variable-Base Soft-Max potential at all. -/
theorem s110_capstone_no_dual_base_softmax_certificate (b : ℝ) :
    ∃ (n m : ℕ) (F : Formula3 n m) (bpt : Fin n → Bool), F.satisfiable ∧
      1 ≤ F.toSystem.totalEnergy (spinOf bpt) ∧
      ∀ b' : Fin n → Bool, hammingLe bpt b' 3 →
        F.toSystem.totalEnergy (spinOf b') ≤ F.toSystem.totalEnergy (spinOf bpt) →
          dbSoftMax b (fun j => F.toSystem.clauseEnergy (spinOf b') j)
            = dbSoftMax b (fun j => F.toSystem.clauseEnergy (spinOf bpt) j) :=
  no_clause_energy_certificate_exists (fun m => @dbSoftMax m b)

/-- [Fable] EUREKA (§110): the Layer-39 soft-max objective decides 3-SAT EXACTLY.  At any probe
    base whose `M`-term carry defect is below `1/8`, the formula is satisfiable iff the closed-form
    potential dips below `1/8` somewhere in the box.  Combined with CAPSTONE 1–4 this is the precise
    statement of what Sheet 004 achieves and what it does not: the objective is a correct and
    smooth reformulation of 3-SAT, and it is exactly as hard. -/
theorem s110_eureka_softmax_decides_3sat {n M : ℕ} (F : Formula3 n (M + 1)) {b : ℝ} (hb : 1 < b)
    (hdef : dbLam b ((M:ℝ) + 1) < 1 / 8) :
    F.satisfiable ↔ ∃ x : Fin n → ℝ, (∀ i, InBox (x i)) ∧
      dbSoftMax b (fun j => F.toSystem.clauseEnergy x j) < 1 / 8 := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨spinOf a, fun i => by unfold spinOf; split_ifs <;> constructor <;> norm_num, ?_⟩
    have hz : ∀ j, F.toSystem.clauseEnergy (spinOf a) j = 0 := fun j =>
      (claim019_clause_energy_zero_iff_sat _ _ _).2 ((F.clauseSat_spinOf_iff a j).2 (ha j))
    have hval : dbSoftMax b (fun j => F.toSystem.clauseEnergy (spinOf a) j)
        = dbLam b ((M:ℝ) + 1) := by
      unfold dbSoftMax
      congr 1
      rw [Finset.sum_congr rfl (fun j _ => by rw [hz j, Real.rpow_zero] :
        ∀ j ∈ (Finset.univ : Finset (Fin (M + 1))),
          b ^ (F.toSystem.clauseEnergy (spinOf a) j) = (1:ℝ)),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast
      ring
    rw [hval]
    exact hdef
  · rintro ⟨x, -, hsm⟩
    obtain ⟨hsup, -⟩ := s110_claim147_softmax_sandwich hb
      (fun j => F.toSystem.clauseEnergy x j)
    refine s110_claim105_sup_criterion_decides F
      (δ := Finset.univ.sup' Finset.univ_nonempty (fun j => F.toSystem.clauseEnergy x j))
      (by linarith) (fun j => Finset.le_sup' _ (Finset.mem_univ j))

end
