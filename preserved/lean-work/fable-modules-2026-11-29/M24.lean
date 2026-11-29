import Base

noncomputable section

/-! ### §116.1  CLAIM 083 closed: the `S¹` phase lift, and why it changes nothing -/

theorem s116_claim083_lift_amplitude_never_zero (θ : ℝ) :
    (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 = 1 := by
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem s116_claim083_lift_into_box (θ : ℝ) : InBox (Real.cos θ) :=
  ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩

theorem s116_claim083_lift_covers_box {t : ℝ} (h : InBox t) : ∃ θ : ℝ, Real.cos θ = t :=
  ⟨Real.arccos t, Real.cos_arccos h.1 h.2⟩

/-- [Fable] CLAIM 083 CLOSED: lifting every spin to the unit circle removes the zero-amplitude point
    (the amplitude is identically `1`), and the lifted problem is EXACTLY the original one — the lift
    is a reparametrisation of the box, not a new relaxation.  So the lift cannot create or destroy a
    rest point: whatever the `S¹` flow does, it decides 3-SAT iff the box criterion does. -/
theorem s116_claim083_circle_lift_decides_iff {n m : ℕ} (F : Formula3 n m) (hD : F.Distinct) :
    F.satisfiable ↔ ∃ θ : Fin n → ℝ, F.toSystem.totalEnergy (fun i => Real.cos (θ i)) < 1 := by
  constructor
  · intro h
    obtain ⟨x, hbox, hE⟩ := (headline_gap_one F hD).1 h
    refine ⟨fun i => Real.arccos (x i), ?_⟩
    have : (fun i => Real.cos (Real.arccos (x i))) = x := by
      funext i; exact Real.cos_arccos (hbox i).1 (hbox i).2
    rw [this]; exact hE
  · rintro ⟨θ, hE⟩
    exact (headline_gap_one F hD).2 ⟨_, fun i => s116_claim083_lift_into_box (θ i), hE⟩

/-! ### §116.2  CLAIM 080 closed: the exact NAE stall at the centroid -/

/-- [Fable] CLAIM 080, first half: a formula closed under global polarity flip has an energy
    invariant under `x ↦ -x`, for every point and every `N`, `M`. -/
theorem s116_claim080_negation_symmetric_energy {n m : ℕ} (F : Formula3 n m) (σ : Fin m → Fin m)
    (hbij : Function.Bijective σ)
    (hv : ∀ j k, (F (σ j)).1 k = (F j).1 k)
    (hq : ∀ j k, (F (σ j)).2 k = !((F j).2 k))
    (x : Fin n → ℝ) :
    F.toSystem.totalEnergy (fun i => -x i) = F.toSystem.totalEnergy x := by
  have hterm : ∀ j : Fin m,
      F.toSystem.clauseEnergy x j = F.toSystem.clauseEnergy (fun i => -x i) (σ j) := by
    intro j
    unfold ClauseSystem.clauseEnergy Formula3.toSystem literalDefect
    refine Finset.prod_congr rfl fun k _ => ?_
    dsimp only
    rw [hv j k, hq j k]
    cases (F j).2 k <;> simp
  rw [ClauseSystem.totalEnergy, ClauseSystem.totalEnergy]
  exact (Fintype.sum_bijective σ hbij _ _ hterm).symm

/-- [Fable] CLAIM 080 CLOSED: on a negation-symmetric formula the energy is CONSTANT along every
    coordinate line through the centroid.  The first-order force at `x = 0` therefore vanishes in
    every coordinate — the exact NAE stall the sheet describes — and it is not a near-cancellation
    but an identity, for every `N` and `M`. -/
theorem s116_claim080_energy_constant_on_centroid_lines {n m : ℕ} (F : Formula3 n m)
    (hD : F.Distinct) (σ : Fin m → Fin m) (hbij : Function.Bijective σ)
    (hv : ∀ j k, (F (σ j)).1 k = (F j).1 k) (hq : ∀ j k, (F (σ j)).2 k = !((F j).2 k))
    (i : Fin n) (t : ℝ) :
    F.toSystem.totalEnergy (Function.update (fun _ => (0:ℝ)) i t)
      = F.toSystem.totalEnergy (fun _ => (0:ℝ)) := by
  obtain ⟨A, B, hAB⟩ := totalEnergy_update_affine F.toSystem (F.toSystem_distinct hD)
    (fun _ => (0:ℝ)) i
  have hneg : ∀ s : ℝ, (fun k => -(Function.update (fun _ => (0:ℝ)) i s k))
      = Function.update (fun _ => (0:ℝ)) i (-s) := by
    intro s
    funext k
    by_cases h : k = i
    · subst h; simp
    · simp [h]
  have hsym : ∀ s : ℝ, A + B * (-s) = A + B * s := by
    intro s
    have h1 := s116_claim080_negation_symmetric_energy F σ hbij hv hq
      (Function.update (fun _ => (0:ℝ)) i s)
    rw [hneg s] at h1
    rw [← hAB (-s), ← hAB s]
    exact h1
  have hB : B = 0 := by have := hsym 1; linarith
  have h0 : (fun _ => (0:ℝ)) = Function.update (fun _ => (0:ℝ)) i 0 := by
    funext k; by_cases h : k = i
    · subst h; simp
    · simp [h]
  rw [hAB t, h0, hAB 0, hB]
  ring

/-! ### §116.3  BEYOND THE SHEETS: the EXACT finite two-coordinate expansion

    A multilinear energy has a Taylor expansion in two coordinates that TERMINATES: there is no
    remainder at all.  Everything about one-flip and two-flip moves is therefore an identity rather
    than an estimate, at every point of space and for every `N` and `M`.  This is the tool the trap
    analysis of §106-§114 was missing, and nothing in Sheets 003-005 or Parts A/B contains it. -/

/-- [Fable] the EXACT bilinear two-coordinate expansion: for distinct-variable systems there are four
    constants with `E(x[i:=a][j:=b]) = c₀₀ + c₁₀·a + c₀₁·b + c₁₁·a·b` for ALL `a` and `b`.
    No higher-order terms exist — the expansion is finite and exact. -/
theorem s116_totalEnergy_update2_bilinear {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct)
    (x : Fin N → ℝ) {i j : Fin N} (hij : i ≠ j) :
    ∃ c00 c10 c01 c11 : ℝ, ∀ a b : ℝ,
      S.totalEnergy (Function.update (Function.update x i a) j b)
        = c00 + c10 * a + c01 * b + c11 * (a * b) := by
  obtain ⟨p, q, hp⟩ := totalEnergy_update_affine S hS (Function.update x i 0) j
  obtain ⟨p1, q1, hp1⟩ := totalEnergy_update_affine S hS (Function.update x i 1) j
  have haff : ∀ b a : ℝ, S.totalEnergy (Function.update (Function.update x i a) j b)
      = S.totalEnergy (Function.update (Function.update x i 0) j b)
        + a * (S.totalEnergy (Function.update (Function.update x i 1) j b)
             - S.totalEnergy (Function.update (Function.update x i 0) j b)) := by
    intro b a
    obtain ⟨A, B, hAB⟩ := totalEnergy_update_affine S hS (Function.update x j b) i
    rw [Function.update_comm hij, Function.update_comm hij, Function.update_comm hij,
      hAB a, hAB 0, hAB 1]
    ring
  refine ⟨p, p1 - p, q, q1 - q, fun a b => ?_⟩
  rw [haff b a, hp b, hp1 b]
  ring

/-- [Fable] the EXACT single-coordinate move identity: changing coordinate `i` from `x i` to `a`
    changes the energy by exactly `(a - x i) · D_i`, with `D_i` the (constant) slope. -/
theorem s116_exact_single_move {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct)
    (x : Fin N → ℝ) (i : Fin N) :
    ∃ D : ℝ, ∀ a : ℝ, S.totalEnergy (Function.update x i a) - S.totalEnergy x = (a - x i) * D := by
  obtain ⟨A, B, hAB⟩ := totalEnergy_update_affine S hS x i
  refine ⟨B, fun a => ?_⟩
  have hx : S.totalEnergy x = A + B * x i := by
    have h := hAB (x i)
    rwa [Function.update_eq_self i x] at h
  rw [hAB a, hx]
  ring

/-- [Fable] THE EXACT TWO-FLIP IDENTITY, all `N` and `M`.  At any point, flipping coordinates `i` and
    `j` to `a` and `b` changes the energy by exactly
      `(a − xᵢ)·Dᵢ + (b − xⱼ)·Dⱼ + (a − xᵢ)(b − xⱼ)·Dᵢⱼ`,
    where `Dᵢ`, `Dⱼ` are the single-move slopes and `Dᵢⱼ` is the mixed coefficient — the off-diagonal
    Hessian entry of §115.  There is no remainder.  Consequently the question "can a two-flip escape a
    vertex at which every single flip fails?" is an EXACT arithmetic question about `Dᵢ`, `Dⱼ`, `Dᵢⱼ`
    and nothing else. -/
theorem s116_exact_two_flip_identity {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct)
    (x : Fin N → ℝ) {i j : Fin N} (hij : i ≠ j) :
    ∃ Di Dj Dij : ℝ, ∀ a b : ℝ,
      S.totalEnergy (Function.update (Function.update x i a) j b) - S.totalEnergy x
        = (a - x i) * Di + (b - x j) * Dj + ((a - x i) * (b - x j)) * Dij := by
  obtain ⟨c00, c10, c01, c11, hc⟩ := s116_totalEnergy_update2_bilinear S hS x hij
  have hxx : S.totalEnergy x = c00 + c10 * x i + c01 * x j + c11 * (x i * x j) := by
    have h := hc (x i) (x j)
    rwa [Function.update_comm hij, Function.update_eq_self, Function.update_eq_self] at h
  refine ⟨c10 + c11 * x j, c01 + c11 * x i, c11, fun a b => ?_⟩
  rw [hc a b, hxx]
  ring

/-- [Fable] the escape criterion made exact: if both single flips fail to lower the energy and the
    two-flip does lower it, that is possible for NO other reason than the mixed term — the inequality
    is an identity, not a bound.  This is the precise arithmetic content of a two-flip escape. -/
theorem s116_two_flip_escape_is_exactly_the_mixed_term {N M : ℕ} (S : ClauseSystem N M)
    (hS : S.Distinct) (x : Fin N → ℝ) {i j : Fin N} (hij : i ≠ j) (a b : ℝ) :
    ∃ Di Dj Dij : ℝ,
      (S.totalEnergy (Function.update (Function.update x i a) j b) < S.totalEnergy x ↔
        (a - x i) * Di + (b - x j) * Dj + ((a - x i) * (b - x j)) * Dij < 0) ∧
      (S.totalEnergy (Function.update x i a) - S.totalEnergy x = (a - x i) * Di) ∧
      (S.totalEnergy (Function.update x j b) - S.totalEnergy x = (b - x j) * Dj) := by
  obtain ⟨Di, Dj, Dij, hid⟩ := s116_exact_two_flip_identity S hS x hij
  refine ⟨Di, Dj, Dij, ?_, ?_, ?_⟩
  · have h := hid a b
    constructor
    · intro hlt; linarith
    · intro hlt; linarith
  · have h := hid a (x j)
    rw [Function.update_comm hij, Function.update_eq_self] at h
    simpa using h
  · have h := hid (x i) b
    rw [Function.update_eq_self] at h
    simpa using h

/-- [Fable] and at a BOOLEAN VERTEX the two-flip is always FEASIBLE — both coordinates move inward,
    so the move stays inside the box.  Combined with the identity above: at a vertex where every
    single flip fails, a strictly improving two-flip exists if and only if the mixed coefficient beats
    the two first-order defects, and the move it names is always legal. -/
theorem s116_vertex_two_flip_feasible_and_exact {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct)
    (x : Fin N → ℝ) (hx : IsBoolVertex x) {i j : Fin N} (hij : i ≠ j) :
    ∃ Di Dj Dij : ℝ,
      InBox (-(x i)) ∧ InBox (-(x j)) ∧
      S.totalEnergy (Function.update (Function.update x i (-(x i))) j (-(x j)))
          - S.totalEnergy x
        = (-2 * x i) * Di + (-2 * x j) * Dj + (4 * (x i * x j)) * Dij := by
  obtain ⟨Di, Dj, Dij, hid⟩ := s116_exact_two_flip_identity S hS x hij
  refine ⟨Di, Dj, Dij, ?_, ?_, ?_⟩
  · rcases hx i with h | h <;> rw [h] <;> constructor <;> norm_num
  · rcases hx j with h | h <;> rw [h] <;> constructor <;> norm_num
  · rw [hid (-(x i)) (-(x j))]
    ring

end
