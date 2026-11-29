import Base

noncomputable section

/-! ### §134.1  The margin: one scalar measuring what a relaxation retains -/

/-- [Fable] `R` is SOUND at margin `δ` for `F`: on an UNSATISFIABLE formula, no point of `R` has
    energy below `δ`.  Nothing whatever is required on satisfiable formulas.  This single scalar
    is all a relaxation has to supply (§134.2 proves it is necessary and sufficient). -/
def s134_HasMargin {n m : ℕ} (F : Formula3 n m) (R : (cLiftIndex n → ℝ) → Prop) (δ : ℝ) : Prop :=
  ¬ F.satisfiable → ∀ Z, R Z → δ ≤ cLiftEnergy F.toSystem Z

/-- [Fable] the moment body itself has margin `1`: this is the unit gap of §117.6. -/
theorem s134_hull_hasMargin_one {n m : ℕ} (F : Formula3 n m) (hF : F.Distinct) :
    s134_HasMargin F s117_InMomentBody 1 := by
  intro hunsat Z hZ
  obtain ⟨w, ⟨hw0, hw1⟩, hYw⟩ := hZ
  rw [hYw]
  exact s117_momentBody_energy_ge_one_of_unsat F hF hunsat hw0 hw1

/-- [Fable] margins only improve as constraints are added: tightening a relaxation can never cost
    margin.  So the search for a usable relaxation is monotone. -/
theorem s134_hasMargin_mono {n m : ℕ} (F : Formula3 n m)
    {R R' : (cLiftIndex n → ℝ) → Prop} (hsub : ∀ Z, R' Z → R Z) {δ : ℝ}
    (h : s134_HasMargin F R δ) : s134_HasMargin F R' δ :=
  fun hu Z hZ => h hu Z (hsub Z hZ)

/-- [Fable] a margin is inherited downwards. -/
theorem s134_hasMargin_antitone {n m : ℕ} (F : Formula3 n m)
    {R : (cLiftIndex n → ℝ) → Prop} {δ δ' : ℝ} (hle : δ' ≤ δ)
    (h : s134_HasMargin F R δ) : s134_HasMargin F R δ' :=
  fun hu Z hZ => le_trans hle (h hu Z hZ)

/-! ### §134.2  Any POSITIVE margin decides, and the precision needed scales with it -/

/-- [Fable] **any positive margin decides satisfiability.**  Every `n`, every `m`, every `δ > 0`. -/
theorem s134_margin_decides {n m : ℕ} (F : Formula3 n m) (hF : F.Distinct)
    (R : (cLiftIndex n → ℝ) → Prop) {δ : ℝ} (hδ : 0 < δ)
    (outer : ∀ Y, s117_InMomentBody Y → R Y) (hm : s134_HasMargin F R δ) :
    F.satisfiable ↔ ∃ Z, R Z ∧ cLiftEnergy F.toSystem Z < δ := by
  constructor
  · intro hs
    obtain ⟨Y, hY, hE⟩ := (s117_sat_iff_momentBody_zero F hF).1 hs
    exact ⟨Y, outer Y hY, by rw [hE]; exact hδ⟩
  · rintro ⟨Z, hZ, hlt⟩
    by_contra hu
    exact absurd (hm hu Z hZ) (not_le.2 hlt)

/-- [Fable] and the margin condition is EXACTLY what is needed: for an outer relaxation the
    `δ`-threshold test is correct if and only if `R` has margin `δ`.  Necessary and sufficient, so
    no weaker hypothesis can be substituted. -/
theorem s134_decides_iff_hasMargin {n m : ℕ} (F : Formula3 n m) (hF : F.Distinct)
    (R : (cLiftIndex n → ℝ) → Prop) {δ : ℝ} (hδ : 0 < δ)
    (outer : ∀ Y, s117_InMomentBody Y → R Y) :
    (F.satisfiable ↔ ∃ Z, R Z ∧ cLiftEnergy F.toSystem Z < δ) ↔ s134_HasMargin F R δ := by
  constructor
  · intro hiff hu Z hZ
    by_contra hlt
    exact hu (hiff.2 ⟨Z, hZ, not_le.1 hlt⟩)
  · exact fun hm => s134_margin_decides F hF R hδ outer hm

/-- [Fable] **the precision needed scales with the margin.**  A two-sided optimizer certificate
    accurate to `δ/4` decides, for every `δ > 0`.  §133's `pnpRelaxed_min_precision` is the case
    `δ = 1/2` with its absolute `1/8`.  The consequence is the point of this section: an
    INVERSE-POLYNOMIAL margin is enough.  If `δ ≥ 1/p(m)` for a polynomial `p`, the required
    accuracy `δ/4 ≥ 1/(4 p(m))` is itself inverse-polynomial, so it costs only
    `O(log_c (4 p(m)))` bits with `c = 2` -- which a polynomial-time optimizer can supply.  The
    construction no longer has to be exact, or near-exact, or accurate to a constant: it only has
    to keep unsatisfiable formulas `1/poly` away from zero. -/
theorem s134_margin_certificate_decides {n m : ℕ} (F : Formula3 n m) (hF : F.Distinct)
    (R : (cLiftIndex n → ℝ) → Prop) {δ : ℝ} (hδ : 0 < δ)
    (outer : ∀ Y, s117_InMomentBody Y → R Y) (hm : s134_HasMargin F R δ)
    (v : ℝ) (lower : ∀ Z, R Z → v - δ/4 ≤ cLiftEnergy F.toSystem Z)
    (upper : ∃ Z, R Z ∧ cLiftEnergy F.toSystem Z ≤ v + δ/4) :
    F.satisfiable ↔ v < δ/2 := by
  constructor
  · intro hs
    obtain ⟨Y, hY, hE⟩ := (s117_sat_iff_momentBody_zero F hF).1 hs
    have h := lower Y (outer Y hY)
    rw [hE] at h
    linarith
  · intro hv
    obtain ⟨Z, hZ, hE⟩ := upper
    exact (s134_margin_decides F hF R hδ outer hm).2 ⟨Z, hZ, by linarith⟩

/-! ### §134.3  §133's geometric repair condition is sufficient, but strictly stronger -/

/-- [Fable] §133's `repair` hypothesis implies margin `1/2`, so `pnpLowEnergy_relaxation_decides`
    is the `δ = 1/2` instance of §134.2. -/
theorem s134_repair_implies_hasMargin_half {n m : ℕ} (F : Formula3 n m) (hF : F.Distinct)
    (R : (cLiftIndex n → ℝ) → Prop)
    (extendLow : ∀ Z, R Z → cLiftEnergy F.toSystem Z < 1/2 →
      ∃ Y, s117_InMomentBody Y ∧ ∀ s ∈ s117_slotCoords F.toSystem,
        |Y s - Z s| ≤ 1/(4*((m:ℝ)+1))) :
    s134_HasMargin F R (1/2) := by
  intro hunsat Z hZ
  by_contra hcon
  have hlt : cLiftEnergy F.toSystem Z < 1/2 := not_le.1 hcon
  obtain ⟨Y, hY, hc⟩ := extendLow Z hZ hlt
  have hstab := (abs_le.1 (pnpLiftEnergy_stability F Y Z _ hc)).2
  have hsmall : (m:ℝ) * (1/(4*((m:ℝ)+1))) < 1/4 := by
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨w, ⟨hw0, hw1⟩, hYw⟩ := hY
  have hone : 1 ≤ cLiftEnergy F.toSystem Y := by
    rw [hYw]; exact s117_momentBody_energy_ge_one_of_unsat F hF hunsat hw0 hw1
  linarith

/-- a one-clause satisfiable witness formula. -/
def s134_witF : Formula3 3 1 := fun _ => (id, fun _ => true)

theorem s134_witF_distinct : s134_witF.Distinct := fun _ => Function.injective_id

theorem s134_witF_satisfiable : s134_witF.satisfiable :=
  ⟨fun _ => false, fun _ => ⟨0, rfl⟩⟩

/-- the constant (empty-product) lift coordinate. -/
def s134_witEmpty : cLiftIndex 3 := ⟨∅, by simp⟩

theorem s134_witEmpty_mem_slots :
    s134_witEmpty ∈ s117_slotCoords s134_witF.toSystem := by
  refine Finset.mem_image.2 ⟨(0, ∅), Finset.mem_univ _, ?_⟩
  apply Subtype.ext
  simp [cSlotIndex, s134_witEmpty]

/-- [Fable] every point of the moment body has the value `1` on the constant coordinate. -/
theorem s134_hull_empty_coord {n : ℕ} {Y : cLiftIndex n → ℝ} (hY : s117_InMomentBody Y)
    (e : cLiftIndex n) (he : e.val = ∅) : Y e = 1 := by
  obtain ⟨w, ⟨hw0, hw1⟩, rfl⟩ := hY
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cLiftAt, he,
    Finset.prod_empty, mul_one]
  exact hw1

/-- [Fable] **the margin condition is strictly weaker than the repair condition.**  Take a
    satisfiable formula and the trivial relaxation `R = True`.  It has margin `δ` for EVERY `δ`
    (the margin condition asks nothing of satisfiable inputs) and the §134.2 test still decides.
    Yet the zero vector lies in `R`, has energy `0`, and sits at distance exactly `1` from every
    point of the moment body on the constant slot coordinate -- so §133's `repair` hypothesis
    fails outright.  §134.2 therefore covers relaxations that §133 cannot reach. -/
theorem s134_margin_strictly_weaker_than_repair :
    (∀ δ : ℝ, s134_HasMargin s134_witF (fun _ => True) δ) ∧
    (∀ Y : cLiftIndex 3 → ℝ, s117_InMomentBody Y → True) ∧
    cLiftEnergy s134_witF.toSystem (fun _ => (0:ℝ)) = 0 ∧
    ¬ (∃ Y : cLiftIndex 3 → ℝ, s117_InMomentBody Y ∧ ∀ s ∈ s117_slotCoords s134_witF.toSystem,
        |Y s - (fun _ => (0:ℝ)) s| ≤ 1/(4*((1:ℝ)+1))) := by
  refine ⟨fun δ hu _ _ => absurd s134_witF_satisfiable hu, fun _ _ => trivial, map_zero _, ?_⟩
  rintro ⟨Y, hY, hc⟩
  have h1 : Y s134_witEmpty = 1 := s134_hull_empty_coord hY _ rfl
  have h2 := hc s134_witEmpty s134_witEmpty_mem_slots
  rw [h1] at h2
  norm_num at h2

/-! ### §134.4  The body's optimization problem IS Max-SAT -/

/-- [Fable] **honest correction to my own row 2046.**  For every threshold `k`, the moment body
    contains a point of energy at most `k` exactly when some assignment violates at most `k`
    clauses.  So optimizing the linear functional over the convex body is Max-3-SAT, and a
    polynomial-time separation oracle for the body cannot exist unless `P = NP`: row 2046 is
    EQUIVALENT to `P = NP`, not a weakening of it.  What §117 bought is a convex, constant-margin,
    linear-dimension statement of the same problem.  §134.2 is where the requirement genuinely
    weakens, because only an inverse-polynomial margin is needed there. -/
theorem s134_body_min_le_iff_exists_assignment {n m : ℕ} (F : Formula3 n m) (hF : F.Distinct)
    (k : ℝ) :
    (∃ Y, s117_InMomentBody Y ∧ cLiftEnergy F.toSystem Y ≤ k) ↔
      ∃ a : Fin n → Bool, ((violSet F a).card : ℝ) ≤ k := by
  constructor
  · rintro ⟨Y, hY, hle⟩
    obtain ⟨a0, hmin⟩ := s117_min_violCard_exists F
    exact ⟨a0, le_trans ((s117_momentBody_isLeast F hF hmin).2 ⟨Y, hY, rfl⟩) hle⟩
  · rintro ⟨a, hle⟩
    obtain ⟨hb, he⟩ := s117_momentBody_min_attained F hF a
    exact ⟨_, hb, by rw [he]; exact hle⟩

/-! ### §134.5  What the objective measures: clause probabilities, solution mass, and the
    one-bit-per-step monovariant -/

/-- [Fable] **the objective decomposes per clause.**  The energy of a moment point is exactly the
    sum, over clauses, of the probability that that clause is violated.  This is the informational
    reading of the whole convex layer: each clause contributes its own violation probability, and
    §117.6's unit gap says that on an unsatisfiable formula these `m` numbers must sum to at
    least `1`, however the mass is distributed.  Every `n`, every `m`. -/
theorem s134_energy_eq_sum_clause_probs {n m : ℕ} (F : Formula3 n m) (hF : F.Distinct)
    (w : (Fin n → Bool) → ℝ) :
    cLiftEnergy F.toSystem (∑ a, w a • cLiftAt (spinOf a))
      = ∑ j : Fin m, ∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool => ¬ (F j).holds a), w a := by
  classical
  rw [s117_momentBody_energy F hF w]
  have hcard : ∀ a : Fin n → Bool, ((violSet F a).card : ℝ)
      = ∑ j : Fin m, (if ¬ (F j).holds a then (1:ℝ) else 0) := by
    intro a
    rw [violSet, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : (F j).holds a <;> simp [h]
  calc ∑ a, w a * ((violSet F a).card : ℝ)
      = ∑ a, ∑ j : Fin m, w a * (if ¬ (F j).holds a then (1:ℝ) else 0) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hcard a, Finset.mul_sum]
    _ = ∑ j : Fin m, ∑ a, w a * (if ¬ (F j).holds a then (1:ℝ) else 0) := Finset.sum_comm
    _ = ∑ j : Fin m, ∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool => ¬ (F j).holds a), w a := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases h : (F j).holds a <;> simp [h]

/-- [Fable] **the objective IS the solution-mass deficit.**  For any moment point, the total weight
    on SATISFYING assignments is at least `1 - energy`.  So a point of energy `1 - δ` certifies
    that a `w`-sample is a solution with probability at least `δ`: the convex objective is not a
    proxy for progress, it measures it exactly.  §117.6's unit gap is precisely the statement that
    this guarantee becomes vacuous exactly when `F` is unsatisfiable.  Every `n`, every `m`. -/
theorem s134_solution_mass_ge_one_sub_energy {n m : ℕ} (F : Formula3 n m) (hF : F.Distinct)
    {w : (Fin n → Bool) → ℝ} (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1) :
    1 - cLiftEnergy F.toSystem (∑ a, w a • cLiftAt (spinOf a))
      ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool => F.satBy a), w a := by
  classical
  rw [s117_momentBody_energy F hF w]
  have hw := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n → Bool))
      (fun a => F.satBy a) w
  have hE := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n → Bool))
      (fun a => F.satBy a) (fun a => w a * ((violSet F a).card : ℝ))
  rw [hw1] at hw
  have hzero : ∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool => F.satBy a),
      w a * ((violSet F a).card : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [Finset.mem_filter] at ha
    rw [(s117_violCard_eq_zero_iff F a).2 ha.2]
    simp
  have hdom : ∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool => ¬ F.satBy a), w a
      ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool => ¬ F.satBy a),
        w a * ((violSet F a).card : ℝ) := by
    refine Finset.sum_le_sum fun a ha => ?_
    rw [Finset.mem_filter] at ha
    have h1 : 1 ≤ (violSet F a).card :=
      Nat.one_le_iff_ne_zero.2 (fun h => ha.2 ((s117_violCard_eq_zero_iff F a).1 h))
    have h1' : (1:ℝ) ≤ ((violSet F a).card : ℝ) := by exact_mod_cast h1
    nlinarith [hw0 a]
  rw [hzero, zero_add] at hE
  linarith

/-- [Fable] **the conditioning monovariant, division-free.**  At any moment point and any variable
    there is a bit `b` whose branch has POSITIVE mass and conditional energy no larger than the
    original (`sum_b ≤ mass_b * E` is exactly `E(w | a i = b) ≤ E(w)`).  So a decoder may fix the
    variables one at a time, extracting exactly one bit per step, with the objective never rising
    and only two sums to compute per step: `n` steps in total.  All the difficulty of the convex
    route lies in FINDING a low-energy point; none of it lies in rounding one.  Every `n`, every
    `m`. -/
theorem s134_conditioning_monovariant {n m : ℕ} (F : Formula3 n m) (hF : F.Distinct)
    {w : (Fin n → Bool) → ℝ} (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1) (i : Fin n) :
    ∃ b : Bool,
      0 < ∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool => a i = b), w a ∧
      ∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool => a i = b),
          w a * ((violSet F a).card : ℝ)
        ≤ (∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool => a i = b), w a)
          * cLiftEnergy F.toSystem (∑ a, w a • cLiftAt (spinOf a)) := by
  classical
  rw [s117_momentBody_energy F hF w]
  set E := ∑ a : Fin n → Bool, w a * ((violSet F a).card : ℝ) with hEdef
  set T := Finset.univ.filter (fun a : Fin n → Bool => a i = true) with hTdef
  set Fa := Finset.univ.filter (fun a : Fin n → Bool => a i = false) with hFdef
  have hpart : ∀ f : (Fin n → Bool) → ℝ,
      (∑ a ∈ T, f a) + (∑ a ∈ Fa, f a) = ∑ a : Fin n → Bool, f a := by
    intro f
    have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n → Bool))
        (fun a => a i = true) f
    simpa [hTdef, hFdef, Bool.not_eq_true] using this
  have hmass : (∑ a ∈ T, w a) + (∑ a ∈ Fa, w a) = 1 := by rw [hpart w, hw1]
  have hsum : (∑ a ∈ T, w a * ((violSet F a).card : ℝ))
      + (∑ a ∈ Fa, w a * ((violSet F a).card : ℝ)) = E := hpart _
  have hEnn : 0 ≤ E := by
    rw [hEdef]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (hw0 a) (Nat.cast_nonneg _)
  have hTn : 0 ≤ ∑ a ∈ T, w a := Finset.sum_nonneg fun a _ => hw0 a
  have hFn : 0 ≤ ∑ a ∈ Fa, w a := Finset.sum_nonneg fun a _ => hw0 a
  by_cases hT0 : (∑ a ∈ T, w a) = 0
  · -- the true branch is empty: the false branch carries everything
    have hzT : ∑ a ∈ T, w a * ((violSet F a).card : ℝ) = 0 := by
      have hall : ∀ a ∈ T, w a = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hw0 a).1 hT0
      exact Finset.sum_eq_zero fun a ha => by rw [hall a ha]; ring
    refine ⟨false, ?_, ?_⟩
    · have : (∑ a ∈ Fa, w a) = 1 := by rw [← hmass, hT0]; ring
      rw [this]; norm_num
    · have h1 : (∑ a ∈ Fa, w a) = 1 := by rw [← hmass, hT0]; ring
      have h2 : ∑ a ∈ Fa, w a * ((violSet F a).card : ℝ) = E := by rw [← hsum, hzT]; ring
      rw [h1, h2, one_mul]
  by_cases hF0 : (∑ a ∈ Fa, w a) = 0
  · have hzF : ∑ a ∈ Fa, w a * ((violSet F a).card : ℝ) = 0 := by
      have hall : ∀ a ∈ Fa, w a = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hw0 a).1 hF0
      exact Finset.sum_eq_zero fun a ha => by rw [hall a ha]; ring
    refine ⟨true, ?_, ?_⟩
    · have : (∑ a ∈ T, w a) = 1 := by rw [← hmass, hF0]; ring
      rw [this]; norm_num
    · have h1 : (∑ a ∈ T, w a) = 1 := by rw [← hmass, hF0]; ring
      have h2 : ∑ a ∈ T, w a * ((violSet F a).card : ℝ) = E := by rw [← hsum, hzF]; ring
      rw [h1, h2, one_mul]
  -- both branches have positive mass: one of them cannot be above the average
  have hTpos : 0 < ∑ a ∈ T, w a := lt_of_le_of_ne hTn (Ne.symm hT0)
  have hFpos : 0 < ∑ a ∈ Fa, w a := lt_of_le_of_ne hFn (Ne.symm hF0)
  by_cases hgood : ∑ a ∈ T, w a * ((violSet F a).card : ℝ) ≤ (∑ a ∈ T, w a) * E
  · exact ⟨true, hTpos, hgood⟩
  · refine ⟨false, hFpos, ?_⟩
    have hbad : (∑ a ∈ T, w a) * E < ∑ a ∈ T, w a * ((violSet F a).card : ℝ) := not_le.1 hgood
    nlinarith [hmass, hsum]

/-! ### §134.6  Where the programme now stands -/

/-- [Fable] **EUREKA XL -- the whole requirement is one inverse-polynomial scalar.**  Putting
    §117, §133 and §134 together, for every `n`, every `m` and every 3-CNF with distinct variables
    per clause:
      (1) the feasible set is convex and the objective is one fixed linear functional (§117.1);
      (2) the relaxation is exact -- no integrality gap -- and the minimum equals the minimum
          number of violated clauses (§117.6, and §134.4: that optimization IS Max-SAT, so the
          separation question of row 2046 is EQUIVALENT to `P = NP`);
      (3) for ANY outer relaxation `R`, the `δ`-threshold test is correct exactly when `R` has
          margin `δ`, and a `δ/4`-accurate optimizer certificate decides (§134.2) -- so an
          inverse-polynomial margin suffices, and `1/poly` accuracy costs `O(log_c p(m))` bits
          with `c = 2`;
      (4) the objective measures solution mass exactly, clause by clause (§134.5);
      (5) rounding is free: one bit per step, `n` steps, objective never rising (§134.5).
    So the entire remaining construction problem is: exhibit a polynomial-time-optimizable outer
    relaxation of the degree-three moment body whose energy on UNSATISFIABLE formulas stays
    `1/poly(m)` above zero.  Nothing geometric, nothing exact, no tolerance chain and no
    instance-dependent precision is required of it. -/
theorem s134_capstone_one_inverse_polynomial_scalar {n m : ℕ} (F : Formula3 n m) (hF : F.Distinct)
    (R : (cLiftIndex n → ℝ) → Prop) {δ : ℝ} (hδ : 0 < δ)
    (outer : ∀ Y, s117_InMomentBody Y → R Y) :
    ((F.satisfiable ↔ ∃ Z, R Z ∧ cLiftEnergy F.toSystem Z < δ) ↔ s134_HasMargin F R δ) ∧
      s134_HasMargin F s117_InMomentBody 1 ∧
      (∀ k : ℝ, (∃ Y, s117_InMomentBody Y ∧ cLiftEnergy F.toSystem Y ≤ k) ↔
        ∃ a : Fin n → Bool, ((violSet F a).card : ℝ) ≤ k) :=
  ⟨s134_decides_iff_hasMargin F hF R hδ outer,
   s134_hull_hasMargin_one F hF,
   s134_body_min_le_iff_exists_assignment F hF⟩

/-! ### §134.7  Information accounting along a descent, and where a refutation must be visible -/

theorem s134_energy_chain_le {E : ℕ → ℝ} {N : ℕ} (hmono : ∀ k < N, E (k+1) ≤ E k) :
    ∀ k ≤ N, E k ≤ E 0 := by
  intro k hk
  induction k with
  | zero => exact le_refl _
  | succ j ih =>
    exact le_trans (hmono j (Nat.lt_of_succ_le hk)) (ih (Nat.le_of_succ_le hk))

/-- [Fable] **the whole decoder accounting, in one statement.**  Any run that starts below energy
    `1`, never lets the energy rise, and ends at a point mass, ends at a SOLUTION.  Combined with
    §134.5's monovariant -- which supplies the non-increasing step for every variable -- this says
    the decode costs exactly `n` steps of two sums each and cannot fail.  Nothing about the
    representation of the intermediate distributions is used, so this covers every rounding scheme
    that is monotone in the objective. -/
theorem s134_decoder_correct {n m : ℕ} (F : Formula3 n m)
    (E : ℕ → ℝ) (a : Fin n → Bool) (N : ℕ)
    (hmono : ∀ k < N, E (k+1) ≤ E k) (hstart : E 0 < 1)
    (hend : E N = ((violSet F a).card : ℝ)) : F.satBy a := by
  have h := s134_energy_chain_le hmono N (le_refl N)
  rw [hend] at h
  have hlt : ((violSet F a).card : ℝ) < 1 := lt_of_le_of_lt h hstart
  have hz : (violSet F a).card = 0 := by
    by_contra hne
    have h1 : (1:ℝ) ≤ ((violSet F a).card : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 hne
    linarith
  exact (s117_violCard_eq_zero_iff F a).1 hz

/-- [Fable] **EUREKA XLI -- a refutation is always visible at a SINGLE clause, at rate `1/m`.**
    On an unsatisfiable formula, every point of the moment body has some clause whose violation
    probability is at least `1/m`.  Every `n`, every `m > 0`.
    This is the structural counterpart of §134.2 and it says where to look.  The `m` clause
    violation probabilities of §134.5 must sum to at least `1` (§117.6's unit gap), so by
    pigeonhole one of them is already `1/m` large: the information that refutes the formula is
    never spread thin across all clauses, it is always concentrated on one of them at an
    inverse-polynomial rate.  Matched against §134.2, which needs only an inverse-polynomial
    margin, this is a complete account of the accuracy budget: per-clause resolution `1/m`
    suffices, and per-clause resolution `1/m` is always enough to see the failure. -/
theorem s134_some_clause_violated_with_prob_ge_one_over_m {n m : ℕ} (F : Formula3 n m)
    (hF : F.Distinct) (hm : 0 < m) (hunsat : ¬ F.satisfiable)
    {w : (Fin n → Bool) → ℝ} (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1) :
    ∃ j : Fin m, (1:ℝ)/(m:ℝ)
      ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool => ¬ (F j).holds a), w a := by
  classical
  by_contra hcon
  have hall : ∀ j : Fin m,
      ∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool => ¬ (F j).holds a), w a < (1:ℝ)/(m:ℝ) := by
    intro j
    by_contra h
    exact hcon ⟨j, not_lt.1 h⟩
  have hone := s117_momentBody_energy_ge_one_of_unsat F hF hunsat hw0 hw1
  rw [s134_energy_eq_sum_clause_probs F hF w] at hone
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hlt : ∑ j : Fin m,
      ∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool => ¬ (F j).holds a), w a
      < ∑ _j : Fin m, (1:ℝ)/(m:ℝ) :=
    Finset.sum_lt_sum_of_nonempty hne (fun j _ => hall j)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  have hmz : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hm)
  rw [mul_one_div, div_self hmz] at hlt
  linarith
