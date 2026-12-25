import ProjectC.CodexGroupAU

noncomputable section

/-! Exact Lean semantics for the Boolean NAE checker used by DECIDER_V1. -/

def naeClauseCheck {n : ℕ} (a : Fin n → Bool) (cl : Fin 3 → Fin n) : Bool :=
  cNAEAU (a (cl 0)) (a (cl 1)) (a (cl 2))

def naeFormulaCheck {n : ℕ} (a : Fin n → Bool)
    (clauses : List (Fin 3 → Fin n)) : Bool :=
  clauses.all (fun cl => naeClauseCheck a cl)

theorem nae_clause_check_iff_not_all_equal
    {n : ℕ} (a : Fin n → Bool) (cl : Fin 3 → Fin n) :
    naeClauseCheck a cl = true ↔
      ¬ (a (cl 0) = a (cl 1) ∧ a (cl 1) = a (cl 2)) := by
  unfold naeClauseCheck cNAEAU
  cases a (cl 0) <;> cases a (cl 1) <;> cases a (cl 2) <;> decide

theorem nae_formula_check_iff_all_clauses
    {n : ℕ} (a : Fin n → Bool) (clauses : List (Fin 3 → Fin n)) :
    naeFormulaCheck a clauses = true ↔
      ∀ cl ∈ clauses, naeClauseCheck a cl = true := by
  unfold naeFormulaCheck
  induction clauses with
  | nil => simp
  | cons cl rest ih =>
      simp only [List.all_cons, Bool.and_eq_true, ih]
      constructor
      · intro h cl' hmem
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact h.1
        · exact h.2 cl' hrest
      · intro h
        constructor
        · exact h cl (by simp)
        · intro cl' hrest
          exact h cl' (by simp [hrest])

theorem nae_clause_check_complement_invariant
    {n : ℕ} (a : Fin n → Bool) (cl : Fin 3 → Fin n) :
    naeClauseCheck (fun v => !(a v)) cl = naeClauseCheck a cl := by
  unfold naeClauseCheck cNAEAU
  cases h0 : a (cl 0) <;> cases h1 : a (cl 1) <;>
    cases h2 : a (cl 2) <;> simp [h0, h1, h2]
