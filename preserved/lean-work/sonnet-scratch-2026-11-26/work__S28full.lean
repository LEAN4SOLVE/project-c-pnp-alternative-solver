import Mathenv.PC
open Real
noncomputable section

/-! # §28  [Sonnet] EUREKA I — multilinearity: the energy box-minimum is MAX-SAT, and the gap is ONE -/

/-- [Sonnet] every clause reads three DISTINCT variables. -/
def ClauseSystem.Distinct {N M : ℕ} (S : ClauseSystem N M) : Prop := ∀ m, Function.Injective (S.v m)

/-- [Sonnet] EUREKA 28.1 (all `N`,`M`): with distinct variables per clause, each clause energy is an
    AFFINE function of any single coordinate (the polynomial is multilinear). -/
theorem clauseEnergy_update_affine {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct)
    (x : Fin N → ℝ) (i : Fin N) (m : Fin M) :
    ∃ A B : ℝ, ∀ t, S.clauseEnergy (Function.update x i t) m = A + B * t := by
  have h := hS m
  have h01 : S.v m 0 ≠ S.v m 1 := fun e => absurd (h e) (by decide)
  have h02 : S.v m 0 ≠ S.v m 2 := fun e => absurd (h e) (by decide)
  have h12 : S.v m 1 ≠ S.v m 2 := fun e => absurd (h e) (by decide)
  unfold ClauseSystem.clauseEnergy
  simp only [Fin.prod_univ_three]
  by_cases a0 : S.v m 0 = i
  · have a1 : S.v m 1 ≠ i := fun e => h01 (a0.trans e.symm)
    have a2 : S.v m 2 ≠ i := fun e => h02 (a0.trans e.symm)
    refine ⟨literalDefect (S.q m 1) (x (S.v m 1)) * literalDefect (S.q m 2) (x (S.v m 2)) / 2,
      -(S.q m 0) * literalDefect (S.q m 1) (x (S.v m 1)) * literalDefect (S.q m 2) (x (S.v m 2)) / 2, fun t => ?_⟩
    simp only [Function.update_apply, a0, a1, a2, ite_true, ite_false, literalDefect]
    ring
  by_cases a1 : S.v m 1 = i
  · have a2 : S.v m 2 ≠ i := fun e => h12 (a1.trans e.symm)
    refine ⟨literalDefect (S.q m 0) (x (S.v m 0)) * literalDefect (S.q m 2) (x (S.v m 2)) / 2,
      -(S.q m 1) * literalDefect (S.q m 0) (x (S.v m 0)) * literalDefect (S.q m 2) (x (S.v m 2)) / 2, fun t => ?_⟩
    simp only [Function.update_apply, a0, a1, a2, ite_true, ite_false, literalDefect]
    ring
  by_cases a2 : S.v m 2 = i
  · refine ⟨literalDefect (S.q m 0) (x (S.v m 0)) * literalDefect (S.q m 1) (x (S.v m 1)) / 2,
      -(S.q m 2) * literalDefect (S.q m 0) (x (S.v m 0)) * literalDefect (S.q m 1) (x (S.v m 1)) / 2, fun t => ?_⟩
    simp only [Function.update_apply, a0, a1, a2, ite_true, ite_false, literalDefect]
    ring
  · refine ⟨literalDefect (S.q m 0) (x (S.v m 0)) * literalDefect (S.q m 1) (x (S.v m 1)) *
      literalDefect (S.q m 2) (x (S.v m 2)), 0, fun t => ?_⟩
    simp only [Function.update_apply, a0, a1, a2, ite_false]
    ring

/-- [Sonnet] EUREKA 28.2: the TOTAL energy is affine in each coordinate. -/
theorem totalEnergy_update_affine {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct)
    (x : Fin N → ℝ) (i : Fin N) :
    ∃ A B : ℝ, ∀ t, S.totalEnergy (Function.update x i t) = A + B * t := by
  choose A B hAB using fun m => clauseEnergy_update_affine S hS x i m
  refine ⟨∑ m, A m, ∑ m, B m, fun t => ?_⟩
  unfold ClauseSystem.totalEnergy
  simp only [hAB, Finset.sum_add_distrib, Finset.sum_mul]

/-- [Sonnet] an affine function on `[-1,1]` is beaten (weakly) by one of its endpoints. -/
theorem exists_endpoint_le (A B t : ℝ) (ht : InBox t) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ A + B * s ≤ A + B * t := by
  obtain ⟨h1, h2⟩ := ht
  by_cases hB : B ≤ 0
  · exact ⟨1, Or.inl rfl, by nlinarith⟩
  · exact ⟨-1, Or.inr rfl, by nlinarith [not_le.1 hB]⟩

/-- [Sonnet] EUREKA 28.3 (rounding lemma, all `N`,`M`): for distinct-variable systems every point of
    the box can be rounded, coordinate by coordinate, to a Boolean vertex WITHOUT INCREASING the energy. -/
theorem rounding_to_vertex {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct)
    {x : Fin N → ℝ} (hx : ∀ i, InBox (x i)) :
    ∃ y : Fin N → ℝ, IsBoolVertex y ∧ S.totalEnergy y ≤ S.totalEnergy x := by
  classical
  have key : ∀ s : Finset (Fin N), ∃ y : Fin N → ℝ, (∀ i, InBox (y i)) ∧
      (∀ i ∈ s, y i = 1 ∨ y i = -1) ∧ (∀ i ∉ s, y i = x i) ∧ S.totalEnergy y ≤ S.totalEnergy x := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨x, hx, by simp, by simp, le_rfl⟩
    | insert a s ha ih =>
      obtain ⟨y, hyb, hys, hyx, hyE⟩ := ih
      obtain ⟨A, B, hAB⟩ := totalEnergy_update_affine S hS y a
      obtain ⟨r, hr, hle⟩ := exists_endpoint_le A B (y a) (hyb a)
      have hyy : Function.update y a (y a) = y := Function.update_eq_self a y
      refine ⟨Function.update y a r, ?_, ?_, ?_, ?_⟩
      · intro i
        by_cases hi : i = a
        · subst hi; simp only [Function.update_self]
          rcases hr with rfl | rfl <;> constructor <;> norm_num
        · simp only [Function.update_of_ne hi]; exact hyb i
      · intro i hi
        by_cases hia : i = a
        · subst hia; simp only [Function.update_self]; exact hr
        · simp only [Function.update_of_ne hia]
          exact hys i (by simpa [hia] using hi)
      · intro i hi
        have hia : i ≠ a := fun e => hi (by simp [e])
        have his : i ∉ s := fun e => hi (Finset.mem_insert_of_mem e)
        simp only [Function.update_of_ne hia]; exact hyx i his
      · have e1 := hAB r
        have e2 := hAB (y a)
        rw [hyy] at e2
        linarith
  obtain ⟨y, -, hy, -, hE⟩ := key Finset.univ
  exact ⟨y, fun i => hy i (Finset.mem_univ i), hE⟩

/-- [Sonnet] EUREKA 28.4 — the GAP IS ONE (all `N`,`M`; distinct variables, well-formed): if the energy
    is `< 1` anywhere in the box then a Boolean vertex satisfies EVERY clause.  (Fable's gap was `1/8`.) -/
theorem eureka_gap_one {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct) (hW : S.WellFormed)
    {x : Fin N → ℝ} (hx : ∀ i, InBox (x i)) (hE : S.totalEnergy x < 1) :
    ∃ y : Fin N → ℝ, IsBoolVertex y ∧ ∀ m, S.ClauseSat y m := by
  classical
  obtain ⟨y, hy, hle⟩ := rounding_to_vertex S hS hx
  refine ⟨y, hy, fun m => ?_⟩
  by_contra hm
  have h1 := claim035_vertex_energy_counts_violated_clauses S hW hy
  have hpos : 0 < (Finset.univ.filter fun m => ¬ S.ClauseSat y m).card :=
    Finset.card_pos.2 ⟨m, by simp [hm]⟩
  have : (1:ℝ) ≤ ((Finset.univ.filter fun m => ¬ S.ClauseSat y m).card : ℝ) := by exact_mod_cast hpos
  linarith


/-- [Sonnet] EUREKA 28.5 (box minimum = vertex minimum = MAX-SAT, all `N`,`M`): for distinct-variable
    systems the minimum of the continuous energy over the whole box is attained at a Boolean vertex. -/
theorem eureka_box_min_at_vertex {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct) :
    ∃ y : Fin N → ℝ, IsBoolVertex y ∧ ∀ x : Fin N → ℝ, (∀ i, InBox (x i)) → S.totalEnergy y ≤ S.totalEnergy x := by
  classical
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin N → Bool))
    (fun a => S.totalEnergy (spinOf a)) ⟨fun _ => true, Finset.mem_univ _⟩
  refine ⟨spinOf a, spinOf_isBoolVertex a, fun x hx => ?_⟩
  obtain ⟨z, hz, hle⟩ := rounding_to_vertex S hS hx
  have hzs : spinOf (fun i => decide (z i = 1)) = z := by
    funext i; unfold spinOf
    rcases hz i with h | h
    · simp [h]
    · simp only [h]; norm_num
  have := ha (fun i => decide (z i = 1)) (Finset.mem_univ _)
  rw [hzs] at this
  exact this.trans hle

/-- [Sonnet] the formula-level shape of Fable's distinct clauses. -/
def Formula3.Distinct {n m : ℕ} (F : Formula3 n m) : Prop := ∀ j, Function.Injective (F j).1

theorem Formula3.toSystem_distinct {n m : ℕ} (F : Formula3 n m) (hF : F.Distinct) :
    F.toSystem.Distinct := fun j => hF j

/-- [Sonnet] EUREKA 28.6 (HEADLINE, gap one; all `n`, `m`): for a Boolean 3-CNF with three distinct variables
    per clause, `F` is satisfiable ⇔ the polynomial energy is `< 1` SOMEWHERE in the box. -/
theorem headline_gap_one {n m : ℕ} (F : Formula3 n m) (hF : F.Distinct) :
    F.satisfiable ↔ ∃ x : Fin n → ℝ, (∀ i, InBox (x i)) ∧ F.toSystem.totalEnergy x < 1 := by
  constructor
  · intro h
    obtain ⟨x, hx, hE⟩ := (headline_satisfiable_iff_energy_below_eighth F).1 h
    exact ⟨x, hx, by linarith⟩
  · rintro ⟨x, hx, hE⟩
    obtain ⟨y, hy, hs⟩ := eureka_gap_one F.toSystem (F.toSystem_distinct hF) F.toSystem_wellFormed hx hE
    exact F.satisfiable_iff_vertex.2 ⟨y, hy, hs⟩

/-- [Sonnet] EUREKA 28.7 (distinctness is NECESSARY): the one-variable system with clauses `(x∨x∨x)`, `(¬x∨¬x∨¬x)`
    is unsatisfiable on every vertex yet has energy `1/4 < 1` at the origin: the gap-one theorem fails
    without distinctness (Fable's `1/8` gap is what survives). -/
theorem eureka_repeated_variable_counterexample :
    ∃ S : ClauseSystem 1 2, S.WellFormed ∧ ¬ S.Distinct ∧
      (∀ x : Fin 1 → ℝ, IsBoolVertex x → ¬ ∀ m, S.ClauseSat x m) ∧
      S.totalEnergy (fun _ => 0) = 1 / 4 := by
  refine ⟨⟨fun _ _ => 0, fun m _ => if m = 0 then 1 else -1⟩, ?_, ?_, ?_, ?_⟩
  · intro m k; unfold IsPolarity; dsimp only; split_ifs <;> simp
  · intro h
    have := h (m := 0) (a₁ := 0) (a₂ := 1) rfl
    exact absurd this (by decide)
  · intro x hx hall
    obtain ⟨k0, hk0⟩ := hall 0
    obtain ⟨k1, hk1⟩ := hall 1
    dsimp only at hk0 hk1
    rcases hx 0 with h | h
    · simp only [h] at hk1; norm_num at hk1
    · simp only [h] at hk0; norm_num at hk0
  · simp [ClauseSystem.totalEnergy, ClauseSystem.clauseEnergy, literalDefect]
    norm_num

/-! ### the box-confined flow step -/

/-- [Sonnet] projection onto `[-1,1]`. -/
def clampBox (t : ℝ) : ℝ := max (-1) (min 1 t)

theorem clampBox_inBox (t : ℝ) : InBox (clampBox t) := by
  unfold clampBox InBox
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

theorem clampBox_of_inBox {t : ℝ} (h : InBox t) : clampBox t = t := by
  unfold clampBox; rw [min_eq_right h.2, max_eq_right h.1]

/-- [Sonnet] one clamped Euler step of the force flow with memory weights `a` and step `h`. -/
def ClauseSystem.flowStep {N M : ℕ} (S : ClauseSystem N M) (h : ℝ) (a : Fin M → ℝ) (x : Fin N → ℝ) :
    Fin N → ℝ := fun i => clampBox (x i + h * S.force a x i)

theorem ClauseSystem.flowStep_inBox {N M : ℕ} (S : ClauseSystem N M) (h : ℝ) (a : Fin M → ℝ)
    (x : Fin N → ℝ) (i : Fin N) : InBox (S.flowStep h a x i) := clampBox_inBox _

/-- [Sonnet] EUREKA 28.8: every satisfying Boolean vertex is a FIXED POINT of the clamped Euler step, for
    all `N`, `M`, every memory state `a ≥ 0` and every step `h ≥ 0`. -/
theorem flowStep_fixes_solution_vertex {N M : ℕ} (S : ClauseSystem N M) (hS : S.WellFormed)
    {x : Fin N → ℝ} (hx : IsBoolVertex x) (hsat : ∀ m, S.ClauseSat x m)
    {a : Fin M → ℝ} (ha : ∀ m, 0 ≤ a m) {h : ℝ} (hh : 0 ≤ h) : S.flowStep h a x = x := by
  funext i
  have hf := claim019_solution_vertex_force_outward S hS hx hsat ha i
  unfold ClauseSystem.flowStep clampBox
  rcases hx i with e | e
  · rw [e] at hf ⊢
    have : 0 ≤ S.force a x i := by linarith
    have : 1 ≤ 1 + h * S.force a x i := by nlinarith
    rw [min_eq_left this]; norm_num
  · rw [e] at hf ⊢
    have : S.force a x i ≤ 0 := by linarith
    have : -1 + h * S.force a x i ≤ -1 := by nlinarith
    rw [min_eq_right (by linarith)]; norm_num; linarith

/-- [Sonnet] the coupled state `(x, a)`: clamped Euler on `x`, forward Euler on the BOUNDED memory law
    (CLAIM 030), started from the origin with unit memory. -/
def ClauseSystem.flowState {N M : ℕ} (S : ClauseSystem N M) (γ δ h : ℝ) : ℕ → (Fin N → ℝ) × (Fin M → ℝ)
  | 0 => (fun _ => 0, fun _ => 1)
  | T + 1 =>
    let s := S.flowState γ δ h T
    (S.flowStep h s.2 s.1, fun m => s.2 m + h * memBounded γ δ (S.clauseEnergy s.1 m) (s.2 m))

theorem ClauseSystem.flowState_inBox {N M : ℕ} (S : ClauseSystem N M) (γ δ h : ℝ) (T : ℕ) (i : Fin N) :
    InBox ((S.flowState γ δ h T).1 i) := by
  cases T with
  | zero => simp [ClauseSystem.flowState, InBox]
  | succ T => exact S.flowStep_inBox _ _ _ i

/-- [Sonnet] OPEN MATTER 032 (the sheet's central conjecture, stated precisely; PROOF OR DISPROOF PENDING):
    there are admissible flow parameters and a polynomial `c·(n+m)^k + c` such that EVERY satisfiable
    distinct-variable 3-CNF drives the energy below `1` within that many steps. -/
def FlowPolynomialConvergence : Prop :=
  ∃ γ δ h : ℝ, 0 < γ ∧ 0 < δ ∧ 0 < h ∧ h * γ * δ ≤ 1 ∧ ∃ c k : ℕ, ∀ n m (F : Formula3 n m),
    F.Distinct → F.satisfiable →
      ∃ T : ℕ, T ≤ c * (n + m) ^ k + c ∧ F.toSystem.totalEnergy (F.toSystem.flowState γ δ h T).1 < 1

theorem open_matter_032_flow_polynomial_convergence : FlowPolynomialConvergence := by
  sorry

/-- [Sonnet] EUREKA 28.9 (CONDITIONAL, proved): if the flow conjecture holds then satisfiability of a
    distinct 3-CNF is EXACTLY the statement "the flow's energy dips below 1 within the polynomial horizon"
    — a one-sided-checkable, polynomially bounded search over the real-valued flow orbit. -/
theorem flow_conjecture_implies_bounded_horizon_criterion (hC : FlowPolynomialConvergence) :
    ∃ γ δ h : ℝ, ∃ c k : ℕ, ∀ n m (F : Formula3 n m), F.Distinct →
      (F.satisfiable ↔ ∃ T : ℕ, T ≤ c * (n + m) ^ k + c ∧
        F.toSystem.totalEnergy (F.toSystem.flowState γ δ h T).1 < 1) := by
  obtain ⟨γ, δ, h, -, -, -, -, c, k, hck⟩ := hC
  refine ⟨γ, δ, h, c, k, fun n m F hF => ⟨fun hs => hck n m F hF hs, ?_⟩⟩
  rintro ⟨T, -, hE⟩
  exact (headline_gap_one F hF).2 ⟨_, fun i => F.toSystem.flowState_inBox γ δ h T i, hE⟩

/-! ### origin energy and the degree-three expansion -/

/-- [Sonnet] EUREKA 28.10: the clause energy is a cubic with an explicit Fourier–Walsh expansion. -/
theorem clauseEnergyProd_expansion (q₁ x₁ q₂ x₂ q₃ x₃ : ℝ) :
    clauseEnergyProd q₁ x₁ q₂ x₂ q₃ x₃ =
      (1 - (q₁ * x₁ + q₂ * x₂ + q₃ * x₃)
         + (q₁ * x₁ * (q₂ * x₂) + q₁ * x₁ * (q₃ * x₃) + q₂ * x₂ * (q₃ * x₃))
         - q₁ * x₁ * (q₂ * x₂) * (q₃ * x₃)) / 8 := by
  unfold clauseEnergyProd literalDefect; ring

/-- [Sonnet] EUREKA 28.11 (all `N`, `M`, NO hypotheses): the energy at the ORIGIN is exactly `M/8`.
    Hence for `M ≥ 8` the flow's starting point lies in the `E ≥ 1` region and must descend by at least `M/8 − 1`. -/
theorem totalEnergy_origin {N M : ℕ} (S : ClauseSystem N M) : S.totalEnergy (fun _ => 0) = (M : ℝ) / 8 := by
  unfold ClauseSystem.totalEnergy ClauseSystem.clauseEnergy literalDefect
  simp [Finset.sum_const]
  ring

/-! ### one ternary-logic instruction per clause; the planted-model bias -/

/-- [Sonnet] the lookup bit of a ternary-logic instruction (AVX-512 `vpternlog`-style) on three bits. -/
def ternlogBit (imm : BitVec 8) (a b c : Bool) : Bool := imm.getLsbD (a.toNat * 4 + b.toNat * 2 + c.toNat)

/-- [Sonnet] the 8-bit immediate that detects "clause with negation flags `n₁ n₂ n₃` is VIOLATED". -/
def clauseImm (n₁ n₂ n₃ : Bool) : BitVec 8 := BitVec.ofNat 8 (2 ^ (n₁.toNat * 4 + n₂.toNat * 2 + n₃.toNat))

/-- [Sonnet] EUREKA 28.12 (decided over ALL 8 flag patterns × 8 inputs): ONE ternary-logic instruction on the
    RAW variable bits decides a whole clause (violated ⇔ every literal false), with no separate XOR/AND
    steps for polarity — the exhaustive truth table is checked by the kernel. -/
theorem clause_violation_is_one_ternlog :
    ∀ n₁ n₂ n₃ a b c : Bool, ternlogBit (clauseImm n₁ n₂ n₃) a b c = ((a == n₁) && (b == n₂) && (c == n₃)) := by
  decide

/-- [Sonnet] EUREKA 28.13: planted 3-SAT bias.  Among the 7 satisfying sign-patterns of a clause, a fixed
    literal agrees with the planted assignment in exactly 4 (so with probability 4/7 > 1/2). -/
theorem planted_clause_counts :
    (Finset.univ.filter (fun p : Fin 3 → Bool => ∃ j, p j = true)).card = 7 ∧
    (∀ k : Fin 3, (Finset.univ.filter (fun p : Fin 3 → Bool => (∃ j, p j = true) ∧ p k = true)).card = 4) ∧
    (∀ k k' : Fin 3, k ≠ k' → (Finset.univ.filter (fun p : Fin 3 → Bool => p k = true ∧ p k' = true)).card = 2) := by
  refine ⟨by decide, by decide, by decide⟩

theorem planted_literal_agreement_four_sevenths (k : Fin 3) :
    ((Finset.univ.filter (fun p : Fin 3 → Bool => (∃ j, p j = true) ∧ p k = true)).card : ℚ) /
      (Finset.univ.filter (fun p : Fin 3 → Bool => ∃ j, p j = true)).card = 4 / 7 := by
  have h7 : (Finset.univ.filter (fun p : Fin 3 → Bool => ∃ j, p j = true)).card = 7 := by decide
  have h4 : (Finset.univ.filter (fun p : Fin 3 → Bool => (∃ j, p j = true) ∧ p k = true)).card = 4 := by
    fin_cases k <;> decide
  rw [h7, h4]; norm_num

/-- [Sonnet] EUREKA 28.14 (all `N`,`M`; multilinearity ⇒ no isolated interior minimum): at any box point with a
    coordinate strictly inside `(-1,1)` there are box points arbitrarily close, differing only in that
    coordinate, whose energy is NO larger.  Local minima of the energy are therefore never strict in the
    interior: the only genuine "traps" live on faces/vertices (cf. Fable's `trapEnergy`). -/
theorem no_isolated_interior_minimum {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct)
    {x : Fin N → ℝ} (hx : ∀ i, InBox (x i)) (i : Fin N) (hlo : -1 < x i) (hhi : x i < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Fin N → ℝ, (∀ j, InBox (y j)) ∧ y ≠ x ∧ |y i - x i| < ε ∧ (∀ j, j ≠ i → y j = x j) ∧
      S.totalEnergy y ≤ S.totalEnergy x := by
  obtain ⟨A, B, hAB⟩ := totalEnergy_update_affine S hS x i
  set d : ℝ := min (ε / 2) (min (1 - x i) (1 + x i)) / 2 with hd
  have hdpos : 0 < d := by
    rw [hd]; have := lt_min (half_pos hε) (lt_min (sub_pos.2 hhi) (by linarith : 0 < 1 + x i)); linarith
  have hd1 : d ≤ ε / 4 := by rw [hd]; have := min_le_left (ε / 2) (min (1 - x i) (1 + x i)); linarith
  have hd2 : d ≤ (1 - x i) / 2 := by
    rw [hd]; have := (min_le_right (ε / 2) (min (1 - x i) (1 + x i))).trans (min_le_left _ _); linarith
  have hd3 : d ≤ (1 + x i) / 2 := by
    rw [hd]; have := (min_le_right (ε / 2) (min (1 - x i) (1 + x i))).trans (min_le_right _ _); linarith
  have hxx : Function.update x i (x i) = x := Function.update_eq_self i x
  have key : ∀ t, InBox t → |t - x i| = d → ∃ y : Fin N → ℝ, (∀ j, InBox (y j)) ∧ y ≠ x ∧
      |y i - x i| < ε ∧ (∀ j, j ≠ i → y j = x j) ∧ S.totalEnergy y = A + B * t := by
    intro t ht htd
    refine ⟨Function.update x i t, ?_, ?_, ?_, ?_, hAB t⟩
    · intro j
      by_cases hj : j = i
      · subst hj; simpa using ht
      · simpa [Function.update_of_ne hj] using hx j
    · intro h
      have := congrFun h i
      simp only [Function.update_self] at this
      have h0 : |t - x i| = 0 := by rw [this]; simp
      linarith
    · simp only [Function.update_self]; rw [htd]; linarith
    · intro j hj; simp [Function.update_of_ne hj]
  have e0 := hAB (x i)
  rw [hxx] at e0
  by_cases hB : 0 ≤ B
  · obtain ⟨y, h1, h2, h3, h4, h5⟩ := key (x i - d) ⟨by linarith, by linarith⟩ (by rw [abs_of_nonpos (by linarith)]; ring)
    exact ⟨y, h1, h2, h3, h4, by rw [h5, e0]; nlinarith⟩
  · obtain ⟨y, h1, h2, h3, h4, h5⟩ := key (x i + d) ⟨by linarith, by linarith⟩ (by rw [abs_of_nonneg (by linarith)]; ring)
    exact ⟨y, h1, h2, h3, h4, by rw [h5, e0]; nlinarith [not_le.1 hB]⟩
