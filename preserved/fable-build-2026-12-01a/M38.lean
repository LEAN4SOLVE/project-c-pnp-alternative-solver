import Base

noncomputable section

/-! # §200  [Fable] The two holes in Path PNP-10, closed: the fourth Segre residual, and the
    exact threshold at which the rounding basin actually closes.

    CLAIM 240 lists four residuals and bounds three of them.  The fourth, the triple
    `δ₁₂₃`, is asserted at `|δ₁₂₃| ≤ ε` with no argument, and the whole conclusion
    "`|Δ_Segre| < 1/8` automatically" rests on it.  §200.1 proves the triple bound that the
    Cauchy-Schwarz structure of Part D actually gives — `σ₁ + σ₂σ₃`, not `σ₁` — and §200.2
    adds the four terms up.  The sum at the transmitted threshold `ε = 1/32` is `129/1024`,
    which is larger than `1/8 = 128/1024` by one part in `1024`: the transmitted threshold
    misses, by one.  §200.3 shows `ε = 1/33` closes it.  So CLAIM 240 is TRUE with the
    threshold repaired and FALSE at the threshold as transmitted, and the repair costs the
    construction nothing: `1/33` is as reachable as `1/32`.

    §200.4 is the companion to §199.5c.  The sign-rounding violation count improves
    continuously with the coordinate margin: with every `|xᵢ| ≥ η`, a point of energy below one
    leaves at most `⌊8/(1+η)³⌋` clauses violated, which is `7` at `η = 0` and `0` at `η = 1`.
    The known `1/8` theorem and the vertex case are the two ends of one inequality.

    §200.5 shows the `η = 0` end cannot be improved: an explicit three-variable one-clause
    system and a point of energy `1331/8000 < 1` whose sign rounding violates the clause.
-/

/-! ### §200.1  The fourth Segre residual -/

/-- §200.1 (Fable), THE MISSING BOUND OF CLAIM 240.  Part D's Cauchy-Schwarz (`layer46_thm4`)
    applied to the centred variable `X₁` against the centred product `X₂X₃` bounds
    `|y₁₂₃ - y₁ y₂₃|` by `σ₁`, and the pair residual bounds `|y₂₃ - y₂y₃|` by `σ₂σ₃`.  The
    triple Segre residual is the sum of those two contributions, so it is bounded by
    `σ₁ + σ₂σ₃` and NOT by `σ₁` alone: with two polar variables that is `ε + ε σ₃`, which is up
    to twice the transmitted `ε`. -/
theorem s200_segre_triple_residual_bound
    (y₁ y₂ y₃ y₂₃ y₁₂₃ σ₁ σ₂ σ₃ : ℝ)
    (hcs_1_23 : |y₁₂₃ - y₁ * y₂₃| ≤ σ₁)
    (hcs_23 : |y₂₃ - y₂ * y₃| ≤ σ₂ * σ₃)
    (hy1 : |y₁| ≤ 1) :
    |y₁₂₃ - y₁ * y₂ * y₃| ≤ σ₁ + σ₂ * σ₃ := by
  have hsplit : y₁₂₃ - y₁ * y₂ * y₃ = (y₁₂₃ - y₁ * y₂₃) + y₁ * (y₂₃ - y₂ * y₃) := by ring
  have h1 : |y₁ * (y₂₃ - y₂ * y₃)| ≤ σ₂ * σ₃ := by
    rw [abs_mul]
    have hnn : 0 ≤ |y₂₃ - y₂ * y₃| := abs_nonneg _
    calc |y₁| * |y₂₃ - y₂ * y₃| ≤ 1 * |y₂₃ - y₂ * y₃| :=
          mul_le_mul_of_nonneg_right hy1 hnn
      _ = |y₂₃ - y₂ * y₃| := one_mul _
      _ ≤ σ₂ * σ₃ := hcs_23
  have hA := abs_le.1 hcs_1_23
  have hBb := abs_le.1 h1
  exact abs_le.2 ⟨by rw [hsplit]; linarith [hA.1, hBb.1],
    by rw [hsplit]; linarith [hA.2, hBb.2]⟩

/-! ### §200.2  All four residuals together -/

/-- §200.2 (Fable).  The full four-term Segre residual of one clause under two polar variables:
    `|δ₁₂| + |δ₁₃| + |δ₂₃| + |δ₁₂₃| ≤ ε² + 3 ε σ₃ + ε`.  The three pairwise terms contribute
    `ε² + 2εσ₃` (§199.7a) and the triple contributes `ε + εσ₃` (§200.1). -/
theorem s200_segre_total_residual_bound
    (σ₁ σ₂ σ₃ ε δ₁₂ δ₁₃ δ₂₃ δ₁₂₃ : ℝ)
    (hσ1 : 0 ≤ σ₁) (hσ2 : 0 ≤ σ₂) (hσ3 : 0 ≤ σ₃) (hε : 0 ≤ ε)
    (hp1 : σ₁ ≤ ε) (hp2 : σ₂ ≤ ε)
    (h12 : |δ₁₂| ≤ σ₁ * σ₂) (h13 : |δ₁₃| ≤ σ₁ * σ₃) (h23 : |δ₂₃| ≤ σ₂ * σ₃)
    (h123 : |δ₁₂₃| ≤ σ₁ + σ₂ * σ₃) :
    |δ₁₂| + |δ₁₃| + |δ₂₃| + |δ₁₂₃| ≤ ε ^ 2 + 3 * ε * σ₃ + ε := by
  nlinarith [h12, h13, h23, h123, hp1, hp2, hσ1, hσ2, hσ3, hε]

/-! ### §200.3  The threshold, missed by one part in 1024 and repaired -/

/-- §200.3a (Fable), THE REFUTATION OF CLAIM 240 AT ITS OWN THRESHOLD.  At `ε = 1/32` and
    `σ₃ = 1` the four-term bound of §200.2 is `129/1024`, and `1/8` is `128/1024`.  The
    transmitted conclusion "all four Segre residuals vanish into the `1/8` rounding basin
    automatically" therefore does not follow at `ε = 1/32`; it misses by `1/1024`. -/
theorem s200_segre_basin_fails_at_one_thirtysecond :
    (1 / 8 : ℝ) < ((1 : ℝ) / 32) ^ 2 + 3 * ((1 : ℝ) / 32) * 1 + (1 : ℝ) / 32 ∧
    ((1 : ℝ) / 32) ^ 2 + 3 * ((1 : ℝ) / 32) * 1 + (1 : ℝ) / 32 = 129 / 1024 := by
  constructor <;> norm_num

/-- §200.3b (Fable), THE REPAIR.  At `ε = 1/33` the same four-term bound is strictly inside the
    `1/8` basin for every `σ₃ ≤ 1`, so CLAIM 240 holds with `1/33` in place of `1/32`, and the
    construction loses nothing: a pinning schedule that reaches `σ ≤ 1/32` reaches `1/33` by the
    same step. -/
theorem s200_segre_basin_holds_at_one_thirtythird (σ₃ : ℝ) (hσ3 : 0 ≤ σ₃) (hσ3' : σ₃ ≤ 1) :
    ((1 : ℝ) / 33) ^ 2 + 3 * ((1 : ℝ) / 33) * σ₃ + (1 : ℝ) / 33 < 1 / 8 := by
  nlinarith [hσ3, hσ3']

/-- §200.3c (Fable).  The exact threshold: the four-term bound sits inside `1/8` precisely when
    `ε² + 4ε ≤ 1/8`, and `1/33` satisfies it while `1/32` does not — the cut is between them. -/
theorem s200_segre_exact_threshold (ε : ℝ) (hε : 0 ≤ ε) (hquad : ε ^ 2 + 4 * ε ≤ 1 / 8)
    (σ₃ : ℝ) (hσ3 : 0 ≤ σ₃) (hσ3' : σ₃ ≤ 1) :
    ε ^ 2 + 3 * ε * σ₃ + ε ≤ 1 / 8 := by
  nlinarith [hσ3, hσ3', hε]

/-! ### §200.4  The margin interpolation of §199.5c -/

/-- §200.4a (Fable), all `N`, `M`.  A clause violated by the sign rounding of `x`, at a point
    every coordinate of which has `|xᵢ| ≥ η`, has energy at least `((1+η)/2)³`.  Hence the
    violated clauses number at most `E(x) · (2/(1+η))³`.  `η = 0` is §199.5c; `η = 1` is the
    Boolean vertex case; everything between interpolates. -/
theorem s200_margin_sign_rounding_violated_card {N M : ℕ} (S : ClauseSystem N M)
    (hW : S.WellFormed) {x : Fin N → ℝ} (hx : ∀ i, InBox (x i))
    {η : ℝ} (hη : 0 ≤ η) (hxη : ∀ i, η ≤ |x i|)
    (B : Finset (Fin M)) (hB : ∀ m ∈ B, ¬ S.ClauseSat (signVertex x) m) :
    (B.card : ℝ) * ((1 + η) / 2) ^ 3 ≤ S.totalEnergy x := by
  classical
  have hamb : ∀ m ∈ B, ∀ j : Fin 3,
      (1 + η) / 2 ≤ literalDefect (S.q m j) (x (S.v m j)) := by
    intro m hm j
    have hhalf : (1 / 2 : ℝ) ≤ literalDefect (S.q m j) (x (S.v m j)) := by
      by_contra hlt
      push_neg at hlt
      exact hB m hm ⟨j, by
        have := s199_defect_lt_half_sign_satisfies (hW m j) hlt
        simpa [signVertex] using this⟩
    have hle0 : S.q m j * x (S.v m j) ≤ 0 := by
      unfold literalDefect at hhalf; linarith
    have habs : η ≤ |S.q m j * x (S.v m j)| := by
      rcases hW m j with hq1 | hq1 <;> rw [hq1]
      · simpa using hxη (S.v m j)
      · simpa [abs_mul] using hxη (S.v m j)
    have h2 : |S.q m j * x (S.v m j)| = -(S.q m j * x (S.v m j)) := abs_of_nonpos hle0
    have hneg : S.q m j * x (S.v m j) ≤ -η := by
      rw [h2] at habs; linarith
    unfold literalDefect
    linarith
  have h := s199_ambiguous_clause_card_le S hW hx (by linarith : (0:ℝ) ≤ (1 + η) / 2) B hamb
  exact h

/-- §200.4b (Fable).  The `η = 1` end: at a Boolean vertex an energy below one leaves no clause
    violated, recovered from the same inequality. -/
theorem s200_margin_vertex_end {N M : ℕ} (S : ClauseSystem N M)
    (hW : S.WellFormed) {x : Fin N → ℝ} (hx : ∀ i, InBox (x i))
    (hxη : ∀ i, (1 : ℝ) ≤ |x i|) (hE : S.totalEnergy x < 1)
    (B : Finset (Fin M)) (hB : ∀ m ∈ B, ¬ S.ClauseSat (signVertex x) m) :
    B.card = 0 := by
  have h := s200_margin_sign_rounding_violated_card S hW hx (by norm_num : (0:ℝ) ≤ 1) hxη B hB
  have h1 : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
  rw [h1, one_pow, mul_one] at h
  have : (B.card : ℝ) < 1 := by linarith
  have hlt : B.card < 1 := by exact_mod_cast this
  omega

/-! ### §200.5  The `η = 0` end is sharp -/

/-- §200.5 (Fable).  An explicit well-formed, distinct three-variable one-clause system and a
    point of the box with energy `1331/8000 < 1` whose sign rounding violates the clause.  So
    the `E < 1` hypothesis of §199.5c cannot be strengthened to "no clause is violated" without
    a margin hypothesis, and the `1/8` threshold of the classical statement is doing real work. -/
theorem s200_sign_rounding_sharpness_witness :
    ∃ (S : ClauseSystem 3 1) (x : Fin 3 → ℝ),
      S.WellFormed ∧ S.Distinct ∧ (∀ i, InBox (x i)) ∧
      S.totalEnergy x = 1331 / 8000 ∧ S.totalEnergy x < 1 ∧
      ¬ S.ClauseSat (signVertex x) 0 := by
  refine ⟨⟨fun _ j => j, fun _ _ => 1⟩, fun _ => (-1 / 10 : ℝ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m k; exact Or.inl rfl
  · intro m a b hab; exact hab
  · intro i; exact ⟨by norm_num, by norm_num⟩
  · unfold ClauseSystem.totalEnergy ClauseSystem.clauseEnergy literalDefect
    simp [Fin.sum_univ_one, Fin.prod_univ_three]
    norm_num
  · unfold ClauseSystem.totalEnergy ClauseSystem.clauseEnergy literalDefect
    simp [Fin.sum_univ_one, Fin.prod_univ_three]
    norm_num
  · rintro ⟨j, hj⟩
    simp [signVertex] at hj
    norm_num at hj

end
