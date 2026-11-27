import ProjectC
set_option linter.style.longLine false
open Real MeasureTheory

noncomputable section

/-! # §75  [Fable] ASI Answer Group A, the open B-claims this turn: the `1/8`-tube volume (B-012, B-020),
the soft-max is 1-Lipschitz in the clause energies so its force bound is proved (B-048, B-071, B-072),
the two-coordinate escape works at EVERY point and escapes a balanced centroid where the first-order
flow is stuck (B-029, B-032, B-034, B-039, B-006, B-021), and the trap-release time is logarithmic in
the memory ceiling, in dual-base form (B-046, B-052). -/

/-! ### B-012 / B-020 — the `L∞` decodable tube has volume `≥ ε^N` for every `ε ≤ 1/4`, independent of `M` -/

/-- [Fable] B-012 (all `N`, `M`; well-formed, `0 ≤ ε ≤ 2`): on the `ε`-corner at a satisfying vertex EVERY
    clause energy is at most `ε/2`.  (Extracted from the total-energy bound of §46, which summed it.) -/
theorem clauseEnergy_le_on_solutionBasin {N M : ℕ} (S : ClauseSystem N M) (hW : S.WellFormed)
    {y : Fin N → ℝ} (hy : IsBoolVertex y) (hsat : ∀ m, S.ClauseSat y m) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε2 : ε ≤ 2) {x : Fin N → ℝ} (hx : x ∈ solutionBasin y ε) (m : Fin M) :
    S.clauseEnergy x m ≤ ε / 2 := by
  have hbox := solutionBasin_subset_box hε0 hε2 hx
  obtain ⟨k, hk⟩ := hsat m
  have hi := mem_solutionBasin_coord hx (S.v m k)
  have hqx : 1 - ε ≤ S.q m k * x (S.v m k) := by
    rcases hy (S.v m k) with hy1 | hy1
    · rw [hy1, mul_one] at hk
      rw [hk, one_mul]
      rw [if_pos hy1] at hi
      exact hi.1
    · have hq : S.q m k = -1 := by rw [hy1] at hk; linarith
      have hne : ¬ y (S.v m k) = 1 := by rw [hy1]; norm_num
      rw [if_neg hne] at hi
      rw [hq]; linarith [hi.2]
  have hd : literalDefect (S.q m k) (x (S.v m k)) ≤ ε / 2 := by unfold literalDefect; linarith
  obtain ⟨hd0, -⟩ := literalDefect_mem_unit (hW m k) (hbox (S.v m k))
  obtain ⟨hc0, hc1⟩ := S.slotCofactor_mem_unit hW hbox m k
  rw [S.clauseEnergy_eq_defect_mul_cofactor x m k]
  nlinarith

/-- [Fable] B-012 — THE `L∞` TUBE'S VOLUME (all `N`, every `M`): for every `0 < ε < 1/4` the set of starts at
    which EVERY clause energy is `< 1/8` (the sheet's `L∞` decodable basin `B_{1/8}`) contains the `ε`-corner at
    any satisfying vertex, whose volume is exactly `ε^N`.  So that basin has volume at least `(1/4 − δ)^N` for
    every `δ > 0`, INDEPENDENT of `M` — unlike the `L¹` basin of §46, whose proved volume `M^{-N}` shrinks with
    the clause count.  (The sheet's stronger reading, that the whole orthant at a solution lies in the tube, is
    refuted by `bset_orthant_not_in_eighth_tube`; the sheet's value `2^{-N}` of the box is therefore not
    attained by this argument, while `(1/4)^N` of the box is.) -/
theorem eighth_tube_volume_lower_bound {N M : ℕ} (S : ClauseSystem N M) (hW : S.WellFormed)
    {y : Fin N → ℝ} (hy : IsBoolVertex y) (hsat : ∀ m, S.ClauseSat y m) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < 1 / 4) :
    (∀ x ∈ solutionBasin y ε, ∀ m, S.clauseEnergy x m < 1 / 8) ∧
      volume (solutionBasin y ε) = ENNReal.ofReal ε ^ N := by
  refine ⟨fun x hx m => ?_, volume_solutionBasin y hε0.le⟩
  have := clauseEnergy_le_on_solutionBasin S hW hy hsat hε0.le (by linarith) hx m
  linarith

/-! ### B-048 / B-071 / B-072 — the soft-max potential is 1-Lipschitz in the clause energies -/

/-- [Fable] B-022…B-026 (shift monotonicity, all `M > 0`, every base `b > 1`): if every clause energy rises by
    at most `δ`, the soft-max potential rises by at most `δ`.  This is the exact reason the potential needs no
    memory ODE: it inherits its modulus of continuity from the clause energies, with constant `1`. -/
theorem softMax_shift_mono {M : ℕ} (hM : 0 < M) {b : ℝ} (hb : 1 < b) (C D : Fin M → ℝ) {δ : ℝ}
    (h : ∀ m, C m ≤ D m + δ) :
    Real.logb b (∑ m, b ^ C m) ≤ Real.logb b (∑ m, b ^ D m) + δ := by
  have hb0 : (0:ℝ) < b := lt_trans zero_lt_one hb
  have hposD : (0:ℝ) < ∑ m, b ^ D m := by
    have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    exact Finset.sum_pos (fun m _ => Real.rpow_pos_of_pos hb0 _) Finset.univ_nonempty
  have hposC : (0:ℝ) < ∑ m, b ^ C m := by
    have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    exact Finset.sum_pos (fun m _ => Real.rpow_pos_of_pos hb0 _) Finset.univ_nonempty
  have hstep : ∑ m, b ^ C m ≤ b ^ δ * ∑ m, b ^ D m := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    calc b ^ C m ≤ b ^ (D m + δ) := Real.rpow_le_rpow_of_exponent_le hb.le (h m)
      _ = b ^ δ * b ^ D m := by rw [Real.rpow_add hb0]; ring
  calc Real.logb b (∑ m, b ^ C m) ≤ Real.logb b (b ^ δ * ∑ m, b ^ D m) :=
        (Real.logb_le_logb hb hposC (by positivity)).2 hstep
    _ = δ + Real.logb b (∑ m, b ^ D m) := by
        rw [Real.logb_mul (by positivity) (ne_of_gt hposD), Real.logb_rpow hb0 (ne_of_gt hb)]
    _ = Real.logb b (∑ m, b ^ D m) + δ := by ring

/-- [Fable] B-048 / B-071 / B-072 — THE SOFT-MAX POTENTIAL IS 1-LIPSCHITZ IN THE CLAUSE ENERGIES (all `M > 0`,
    every base `b > 1`): `|V(C) − V(D)| ≤ max_m |C_m − D_m|`.  No calculus and no Hessian is needed. -/
theorem softMax_lipschitz {M : ℕ} (hM : 0 < M) {b : ℝ} (hb : 1 < b) (C D : Fin M → ℝ) {δ : ℝ}
    (h : ∀ m, |C m - D m| ≤ δ) :
    |Real.logb b (∑ m, b ^ C m) - Real.logb b (∑ m, b ^ D m)| ≤ δ := by
  have h1 := softMax_shift_mono hM hb C D (δ := δ) fun m => by
    have := abs_le.1 (h m); linarith [this.2]
  have h2 := softMax_shift_mono hM hb D C (δ := δ) fun m => by
    have := abs_le.1 (h m); linarith [this.1]
  rw [abs_le]; constructor <;> linarith

/-- [Fable] B-048 (the force bound, all `N`, `M > 0`; well-formed): composing with the proved `3/2`-Lipschitz
    bound of the clause energies, the soft-max potential of a clause system is `3/2`-Lipschitz in the sup norm
    on the box — for EVERY base `b > 1`, so in particular at the sheet's `b = M^8`.  The sheet asserts a force
    bound `B_F ≤ 1/2`; what is proved here is `3/2`, with no hypothesis on `b` and no Hessian. -/
theorem softMax_potential_lipschitz_on_box {N M : ℕ} (S : ClauseSystem N M) (hW : S.WellFormed)
    (hM : 0 < M) {b : ℝ} (hb : 1 < b) {x y : Fin N → ℝ} (hx : ∀ i, InBox (x i)) (hy : ∀ i, InBox (y i))
    {ε : ℝ} (hxy : ∀ i, |x i - y i| ≤ ε) :
    |Real.logb b (∑ m, b ^ S.clauseEnergy x m) - Real.logb b (∑ m, b ^ S.clauseEnergy y m)|
      ≤ 3 / 2 * ε :=
  softMax_lipschitz hM hb _ _ fun m => claim031_clause_energy_lipschitz S hW hx hy hxy m

/-! ### B-029 / B-032 / B-034 / B-039 — the two-coordinate escape, at every point, and at a stuck centroid -/

/-- [Fable] B-029 — THE TWO-COORDINATE ESCAPE, UNCONDITIONALLY (all `N`, `M`; distinct, `i ≠ j`, `s ≠ 0`):
    wherever the mixed coefficient `H_ij` is nonzero, ONE of the two antipodal two-coordinate steps
    `(x_i ± s, x_j ± τ s)` strictly lowers the energy, by at least `|H_ij| s²`.  No critical-point hypothesis
    is needed: the first-order terms cancel between the two antipodes, so the negative curvature alone decides.
    This is the sheet's `O(1)` 2-sparse Hessian escape, in exact form. -/
theorem pair_flip_strict_decrease {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct) (x : Fin N → ℝ)
    {i j : Fin N} (hij : i ≠ j) {s : ℝ} (hs : s ≠ 0) (hH : astraMixed S x i j ≠ 0) :
    ∃ (σ τ : ℝ), (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
      astraGrid S x i j (x i + σ * s) (x j + σ * (τ * s))
        ≤ S.totalEnergy x - |astraMixed S x i j| * s ^ 2 := by
  obtain ⟨τ, hτ, hsum⟩ := astra_pair_flip_negative_curvature S hS x hij s
  have hpos : 0 < |astraMixed S x i j| * s ^ 2 := by
    have h1 : 0 < |astraMixed S x i j| := abs_pos.2 hH
    have h2 : 0 < s ^ 2 := by positivity
    positivity
  by_cases hle : astraGrid S x i j (x i + s) (x j + τ * s)
      ≤ S.totalEnergy x - |astraMixed S x i j| * s ^ 2
  · exact ⟨1, τ, Or.inl rfl, hτ, by simpa using hle⟩
  · refine ⟨-1, τ, Or.inr rfl, hτ, ?_⟩
    rw [not_le] at hle
    have e1 : x i + (-1) * s = x i - s := by ring
    have e2 : x j + (-1) * (τ * s) = x j - τ * s := by ring
    rw [e1, e2]
    linarith

/-- [Fable] the two-clause balanced witness of §32: `(x∨y∨z) ∧ (¬x∨¬y∨¬z)`.  Its energy in closed form. -/
theorem symmetricF_energy (s t u : ℝ) :
    symmetricF.toSystem.totalEnergy (fun i => if i = 0 then s else if i = 1 then t else u)
      = (1 + (s * t + t * u + u * s)) / 4 := by
  simp [ClauseSystem.totalEnergy, ClauseSystem.clauseEnergy, Formula3.toSystem, symmetricF,
    literalDefect, Fin.prod_univ_three, Fin.sum_univ_two]
  ring

/-- [Fable] B-034 / B-039 / B-006 / B-021 — A BALANCED CENTROID THAT THE FIRST-ORDER FLOW CANNOT LEAVE IS LEFT BY
    ONE TWO-COORDINATE STEP.  On the balanced two-clause system the force vanishes identically at the centroid
    for every memory weight (`symmetricF_balanced`, `symmetricF_origin_stuck`: the flow never moves), yet the
    single two-coordinate step `(x₁, x₂) ↦ (η, −η)` lowers the energy from `1/4` to `(1 − η²)/4` for every
    `η ≠ 0`.  So the sheet's claim that a 2-sparse step escapes a first-order-stuck centroid is PROVED here on a
    witness — while the sheet's universal reading `|H_ij(0)| ≥ 1/8` is refuted by the XOR gadget, whose mixed
    coefficient at the centroid is zero (`astraB_xor_two_coordinate_plateau`: its energy is `1/2` on the whole
    plateau, so only a THREE-coordinate step escapes it, `astraB_xor_diagonal_escape`). -/
theorem pair_flip_escapes_stuck_balanced_centroid {η : ℝ} (hη : η ≠ 0) :
    symmetricF.toSystem.Balanced ∧
    symmetricF.toSystem.totalEnergy (fun _ => 0) = 1 / 4 ∧
    symmetricF.toSystem.totalEnergy (fun i => if i = 0 then η else if i = 1 then -η else 0)
      = (1 - η ^ 2) / 4 ∧
    symmetricF.toSystem.totalEnergy (fun i => if i = 0 then η else if i = 1 then -η else 0)
      < symmetricF.toSystem.totalEnergy (fun _ => 0) := by
  have h0 : symmetricF.toSystem.totalEnergy (fun _ => 0) = 1 / 4 := by
    have := symmetricF_energy 0 0 0
    simpa using this
  have h1 : symmetricF.toSystem.totalEnergy (fun i => if i = 0 then η else if i = 1 then -η else 0)
      = (1 - η ^ 2) / 4 := by
    have := symmetricF_energy η (-η) 0
    rw [this]; ring
  refine ⟨symmetricF_balanced, h0, h1, ?_⟩
  rw [h0, h1]
  have : 0 < η ^ 2 := by positivity
  linarith

/-! ### B-046 / B-052 — the trap-release time is logarithmic in the memory ceiling (dual-base form) -/

/-- [Fable] B-046 / B-052 (all parameters): exponential clause memory `a(t) = a₀ e^{κt}` exceeds any ceiling `B`
    at the explicit time `T = (L_{b,c}(B/a₀) + 1)/κ`, LOGARITHMIC in the ceiling — both bases named, no bare
    logarithm.  With the competing weight at a trapped Boolean vertex bounded by `3·M·A_max ≤ 3·M·N²`
    (`claim017_memory_dominance_forces_flip` is the dominance criterion), the release time of a trap is
    `T ≤ (L_{b,c}(3·M·N²/a₀) + 1)/κ = O(L_{b,c}(N)/κ)`, which is the sheet's `O(ln N / γ)`. -/
theorem trap_release_time_logarithmic {b c a₀ κ B : ℝ} (hb0 : 0 < b) (hb1 : b ≠ 1) (hc0 : 0 < c)
    (hc1 : c ≠ 1) (ha : 0 < a₀) (hκ : 0 < κ) (hB : 0 < B) :
    B < a₀ * Real.exp (κ * ((Lbc b c (B / a₀) + 1) / κ)) := by
  have hBa : 0 < B / a₀ := div_pos hB ha
  have hL : Lbc b c (B / a₀) = Real.log (B / a₀) := by
    rw [Lbc_eq_logb_e hb0 hb1 hc0 hc1]
    unfold Real.logb
    rw [Real.log_exp, div_one]
  rw [hL]
  have hcancel : κ * ((Real.log (B / a₀) + 1) / κ) = Real.log (B / a₀) + 1 := by
    field_simp
  rw [hcancel, Real.exp_add, Real.exp_log hBa]
  have he : (1:ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have : a₀ * (B / a₀) = B := by field_simp
  calc B = a₀ * (B / a₀) * 1 := by rw [this]; ring
    _ < a₀ * (B / a₀) * Real.exp 1 := by
        rw [this]
        nlinarith
    _ = a₀ * (B / a₀ * Real.exp 1) := by ring

/-- [Fable] B-046 (the ceiling, all `N`, `M`): the competing memory weight at a trapped vertex is at most
    `3·M·A_max`, so with the sheet's clamp `A_max = N²` the dominance threshold of
    `claim017_memory_dominance_forces_flip` is `3·M·N²`, and the release time above is
    `O(L_{b,c}(N)/κ)` — polynomial data, logarithmic time. -/
theorem trap_competing_weight_bound {N M : ℕ} (A : ℝ) (hA : 0 ≤ A) (a : Fin M → ℝ)
    (ha : ∀ m, 0 ≤ a m) (haA : ∀ m, a m ≤ A) (m₀ : Fin M) :
    3 * ∑ m ∈ Finset.univ.erase m₀, a m ≤ 3 * M * A := by
  have h1 : ∑ m ∈ Finset.univ.erase m₀, a m ≤ ∑ _m ∈ Finset.univ.erase m₀, A :=
    Finset.sum_le_sum fun m _ => haA m
  have h2 : ∑ _m ∈ (Finset.univ.erase m₀ : Finset (Fin M)), A = ((M - 1 : ℕ) : ℝ) * A := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m₀), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have h3 : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
    have : (M - 1 : ℕ) ≤ M := Nat.sub_le M 1
    exact_mod_cast this
  have h4 : ((M - 1 : ℕ) : ℝ) * A ≤ (M : ℝ) * A := mul_le_mul_of_nonneg_right h3 hA
  rw [h2] at h1
  linarith

end
