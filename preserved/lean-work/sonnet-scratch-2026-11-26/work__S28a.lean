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
