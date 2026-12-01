import Base

noncomputable section

/-! # §201  [Fable] The L1/L-infinity mismatch: what the rounding condition actually demands,
    and why the near-polar regime of Path PNP-10 is already adjacent to a solution.

    THE OBSERVATION.  Every threshold mechanism in Sheets 008, 009 and 010 bounds a PER-CLAUSE
    quantity by a CONSTANT: the Segre residuals by `1/32`, the soft-max defect by `1/8`, the
    clause energy by `1/8`.  The rounding condition those mechanisms are aiming at is
    `headline_gap_one`'s `E(x) < 1`, and `E` is a SUM over all `M` clauses.  A constant
    per-clause bound therefore buys an `M`-fold weaker statement than the one needed: the
    mechanisms live in `L-infinity` and the target lives in `L1`.  Sections 201.1 to 201.3 make
    that exact, and 201.4 says what precision is really required: `eps = O(1/M)`, not a constant.

    PRIOR WORK, stated first so nothing is counted twice.  Sonnet reached the same conclusion
    independently, overnight, from the other end: Part I (`ledger/part-h/PART_I_RESULTS.md`,
    results I-1 and I-2) proves the per-clause loss is `eps/2`, so an `M eps / 2` total, and
    exhibits a 4-variable 17-clause family whose disjoint copies make the deficiency `eps M / 68`,
    which beats the `1/8` basin for `M >= 289` at `eps = 1/32`.  That is the tight version of
    201.3 and Sonnet's is the primary statement.  NOTE FOR THE RECORD: the Lean file behind
    Part I (`residual_energy_bound`, `clause_gap`, `family_point`, `deficiency_exceeds_basin`,
    `G17_unsat`) is NOT in commit `bece7d4` -- only the results note is -- so none of those
    names resolve in this file yet and none is cited below.

    WHAT IS NEW HERE, and it is the part that closes the regime rather than bounding it.
    Combine the required precision with the geometry: `eps = O(1/M)` on a transverse standard
    deviation forces every coordinate to within `O(1/M^2)` of `+1` or `-1` (201.5).  A point
    that near the poles has a coordinate margin, and §200.4's margin interpolation then says
    its SIGN ROUNDING violates at most ONE clause (201.6).  So the configuration that the
    near-polar strategy of CLAIM 240 is trying to reach is not a staging post from which an
    algorithm then rounds: it is a point already adjacent to a solution.  The strategy assumes
    what it is for.
-/

/-! ### §201.1  The exact L1 identity between the lift value and the energy -/

/-- §201.1a (Fable).  The degree-three lift of a clause system satisfies
    `L_m(Y) - 8 C_m(y) = Delta_m` clause by clause (`pnp_layer41_thm1`).  Summing, the ENERGY
    and the LIFT VALUE differ by exactly one eighth of the TOTAL residual. -/
theorem s201_energy_lift_total_residual_identity {M : ℕ} (C L Δ : Fin M → ℝ)
    (hid : ∀ m, L m - 8 * C m = Δ m) :
    ∑ m, C m = ((∑ m, L m) - ∑ m, Δ m) / 8 := by
  have h : ∀ m, C m = (L m - Δ m) / 8 := by
    intro m; have := hid m; linarith
  rw [Finset.sum_congr rfl (fun m _ => h m)]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]

/-- §201.1b (Fable).  Hence the energy is controlled by the lift value and the `L1` norm of the
    residuals, and by nothing weaker. -/
theorem s201_energy_le_lift_plus_total_residual {M : ℕ} (C L Δ : Fin M → ℝ)
    (hid : ∀ m, L m - 8 * C m = Δ m) :
    |∑ m, C m - (∑ m, L m) / 8| ≤ (∑ m, |Δ m|) / 8 := by
  rw [s201_energy_lift_total_residual_identity C L Δ hid]
  have hre : ((∑ m, L m) - ∑ m, Δ m) / 8 - (∑ m, L m) / 8 = -((∑ m, Δ m) / 8) := by ring
  rw [hre, abs_neg, abs_div]
  have h8 : |(8 : ℝ)| = 8 := by norm_num
  rw [h8]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by norm_num)

/-! ### §201.2  The rounding condition is an L1 condition -/

/-- §201.2 (Fable).  If the lift value is zero -- the LP optimum a degree-three relaxation
    reports on a satisfiable instance -- then the energy is below one exactly when the TOTAL
    residual is below eight.  This is the condition every threshold mechanism in the sheets is
    actually aiming at. -/
theorem s201_lift_zero_rounds_of_total_residual_lt_eight {M : ℕ} (C L Δ : Fin M → ℝ)
    (hid : ∀ m, L m - 8 * C m = Δ m) (hLP : ∑ m, L m = 0)
    (hsum : (∑ m, |Δ m|) < 8) :
    |∑ m, C m| < 1 := by
  have h := s201_energy_le_lift_plus_total_residual C L Δ hid
  rw [hLP] at h
  simp only [zero_div, sub_zero] at h
  calc |∑ m, C m| ≤ (∑ m, |Δ m|) / 8 := h
    _ < 1 := by linarith

/-! ### §201.3  A constant per-clause threshold cannot meet it -/

/-- §201.3a (Fable).  A per-clause residual bound `eps` gives only the total bound `M eps`. -/
theorem s201_constant_residual_total_bound {M : ℕ} (Δ : Fin M → ℝ) (ε : ℝ)
    (h : ∀ m, |Δ m| ≤ ε) :
    (∑ m, |Δ m|) ≤ (M : ℝ) * ε := by
  calc (∑ m, |Δ m|) ≤ ∑ _m : Fin M, ε := Finset.sum_le_sum (fun m _ => h m)
    _ = (M : ℝ) * ε := by simp [Finset.sum_const, Finset.card_univ, mul_comm]

/-- §201.3b (Fable), THE ARITHMETIC OF THE MISMATCH.  At the transmitted threshold `1/32` the
    total bound reaches eight at `M = 256`, so from `256` clauses on, "every residual below
    `1/32`" supplies NOTHING about the rounding condition.  Sonnet's Part I I-2 gives the tight
    form of this with an explicit family at `M >= 289`; this is the direct arithmetic on the
    residual sum and holds for every system. -/
theorem s201_constant_threshold_vacuous_from_256_clauses (M : ℕ) (hM : 256 ≤ M) :
    ¬ ((M : ℝ) * (1 / 32) < 8) := by
  have h : (256 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  intro hlt
  norm_num at hlt
  linarith

/-- §201.3c (Fable).  The precision a constant-threshold mechanism must actually reach: the
    total condition `M eps < 8` is the per-clause condition `eps < 8/M`.  Nothing in Sheets 008
    to 010 produces a bound that shrinks with `M`. -/
theorem s201_required_precision_is_inverse_m (M : ℕ) (hM : 0 < M) (ε : ℝ) :
    ((M : ℝ) * ε < 8) ↔ (ε < 8 / (M : ℝ)) := by
  have hpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  rw [lt_div_iff₀ hpos, mul_comm]

/-! ### §201.4  What that precision does to the geometry -/

/-- §201.4 (Fable).  A transverse standard deviation below `eps` puts the coordinate within
    `eps^2` of a pole.  With the required `eps = O(1/M)` the coordinate is within `O(1/M^2)` of
    `+1` or `-1`: the near-polar regime is not approximately Boolean, it is Boolean to inverse
    square precision. -/
theorem s201_polar_threshold_forces_near_boolean (y ε : ℝ)
    (hvar : 1 - y ^ 2 ≤ ε ^ 2) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    1 - ε ^ 2 ≤ |y| := by
  rcases le_total (|y|) 1 with hle | hge
  · have hsq : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
    nlinarith [abs_nonneg y]
  · nlinarith [sq_nonneg ε]

/-! ### §201.5  The knockout: the regime is already adjacent to a solution -/

/-- §201.5 (Fable), EUREKA LI.  THE NEAR-POLAR REGIME OF CLAIM 240 IS ALREADY ADJACENT TO A
    SOLUTION, for every `N` and `M`.  Take any well-formed system and any point of the box whose
    every coordinate satisfies `1 - x_i^2 <= 4/81` -- which §201.4 shows is what the required
    precision `eps = O(1/M)` forces as soon as `M >= 9`, and is far weaker than that -- and
    suppose its energy is below one, which is the hypothesis the whole strategy is for.  Then
    the plain SIGN ROUNDING of that point violates AT MOST ONE clause.

    So the configuration Path PNP-10 is trying to reach by pinning is not a staging post: a
    point in it is already one clause away from a satisfying assignment, and the assignment is
    read off by taking signs.  Any schedule that reaches the regime has already done the work
    the regime was supposed to make easy, which is the precise sense in which the strategy
    assumes what it is for. -/
theorem s201_pnp10_near_polar_regime_is_adjacent_to_a_solution {N M : ℕ}
    (S : ClauseSystem N M) (hW : S.WellFormed) {x : Fin N → ℝ} (hbox : ∀ i, InBox (x i))
    (hpolar : ∀ i, 1 - (x i) ^ 2 ≤ 4 / 81) (hE : S.totalEnergy x < 1)
    (B : Finset (Fin M)) (hB : ∀ m ∈ B, ¬ S.ClauseSat (signVertex x) m) :
    B.card ≤ 1 := by
  have hxη : ∀ i, (77 / 81 : ℝ) ≤ |x i| := by
    intro i
    obtain ⟨h1, h2⟩ := hbox i
    have hab : |x i| ≤ 1 := abs_le.2 ⟨h1, h2⟩
    have hsq : (x i) ^ 2 = |x i| ^ 2 := (sq_abs (x i)).symm
    have := hpolar i
    nlinarith [abs_nonneg (x i)]
  have h := s200_margin_sign_rounding_violated_card S hW hbox
    (by norm_num : (0:ℝ) ≤ 77 / 81) hxη B hB
  by_contra hc
  push_neg at hc
  have h2 : (2 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hc
  have hbase : (0 : ℝ) < ((1 + 77 / 81) / 2) ^ 3 := by norm_num
  nlinarith [h, h2, hE, hbase]

/-! ### §201.6  Certified stopping rules from the margin -/

/-- §201.6a (Fable).  A certified coordinate margin of `0.59` and an energy below one leave at
    most ONE clause violated by sign rounding. -/
theorem s201_margin_059_leaves_at_most_one {N M : ℕ}
    (S : ClauseSystem N M) (hW : S.WellFormed) {x : Fin N → ℝ} (hbox : ∀ i, InBox (x i))
    (hxη : ∀ i, (59 / 100 : ℝ) ≤ |x i|) (hE : S.totalEnergy x < 1)
    (B : Finset (Fin M)) (hB : ∀ m ∈ B, ¬ S.ClauseSat (signVertex x) m) :
    B.card ≤ 1 := by
  have h := s200_margin_sign_rounding_violated_card S hW hbox
    (by norm_num : (0:ℝ) ≤ 59 / 100) hxη B hB
  by_contra hc
  push_neg at hc
  have h2 : (2 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hc
  nlinarith [h, h2, hE]

/-- §201.6b (Fable).  A certified margin of `0.26` leaves at most THREE. -/
theorem s201_margin_026_leaves_at_most_three {N M : ℕ}
    (S : ClauseSystem N M) (hW : S.WellFormed) {x : Fin N → ℝ} (hbox : ∀ i, InBox (x i))
    (hxη : ∀ i, (26 / 100 : ℝ) ≤ |x i|) (hE : S.totalEnergy x < 1)
    (B : Finset (Fin M)) (hB : ∀ m ∈ B, ¬ S.ClauseSat (signVertex x) m) :
    B.card ≤ 3 := by
  have h := s200_margin_sign_rounding_violated_card S hW hbox
    (by norm_num : (0:ℝ) ≤ 26 / 100) hxη B hB
  by_contra hc
  push_neg at hc
  have h2 : (4 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hc
  nlinarith [h, h2, hE]

/-! ### §201.7  The same mismatch in the dual-base path -/

/-- §201.7a (Fable).  The soft-max of Functor 5 tracks the WORST clause.  A bound of `1/8` on
    every clause energy -- which is what `E_max <= V_{b,c} < E_max + 1/8` controls -- gives only
    `M/8` on the sum, and that is at least one from `M = 8` clauses on.  So the dual-base
    mechanism of CLAIMS 197 and 238, at the precision it is stated to, certifies nothing about
    the rounding condition for any formula with eight or more clauses. -/
theorem s201_sup_bound_cannot_certify_the_sum {M : ℕ} (C : Fin M → ℝ)
    (h : ∀ m, C m ≤ 1 / 8) :
    (∑ m, C m) ≤ (M : ℝ) / 8 := by
  calc (∑ m, C m) ≤ ∑ _m : Fin M, (1 / 8 : ℝ) := Finset.sum_le_sum (fun m _ => h m)
    _ = (M : ℝ) / 8 := by simp [Finset.sum_const, Finset.card_univ]; ring

/-- §201.7b (Fable).  And the `M`-fold loss is exactly attained, so it is not an artefact of
    the estimate: at the uniform point every clause energy is `1/8` and the sum is `M/8`. -/
theorem s201_sup_bound_loss_is_attained (M : ℕ) :
    (∑ _m : Fin M, (1 / 8 : ℝ)) = (M : ℝ) / 8 := by
  simp [Finset.sum_const, Finset.card_univ]; ring

/-- §201.7c (Fable).  From eight clauses on, an `L-infinity` bound of `1/8` is consistent with
    an energy of at least one, so it cannot imply the rounding hypothesis. -/
theorem s201_sup_bound_vacuous_from_eight_clauses (M : ℕ) (hM : 8 ≤ M) :
    (1 : ℝ) ≤ (M : ℝ) / 8 := by
  have : (8 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  linarith

end
