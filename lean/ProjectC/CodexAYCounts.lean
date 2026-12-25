import ProjectC.CodexGroupAY

/-! Exact occurrence counts for the local AY punctured-Fano gadget.  These
counts are the concrete degree budget used by the strict-DEG4 construction:
terminals occur twice and private internal variables occur three times. -/

def pfanoSlotClausesAY : List (Fin 3 → Fin 7) :=
  [ ![0, 3, 4], ![0, 5, 6], ![1, 3, 5],
    ![1, 4, 6], ![2, 3, 6], ![2, 4, 5] ]

def pfanoSlotOccurrencesAY (j : Fin 7) : ℕ :=
  pfanoSlotClausesAY.countP (fun cl => ∃ i : Fin 3, cl i = j)

theorem groupAY_pfano_occurrence_counts
    :
    (∀ j : Fin 3, pfanoSlotOccurrencesAY ⟨j.val, by omega⟩ = 2) ∧
    (∀ j : Fin 4, pfanoSlotOccurrencesAY ⟨j.val + 3, by omega⟩ = 3) := by
  constructor
  · intro j
    fin_cases j <;> decide
  · intro j
    fin_cases j <;> decide

theorem groupAY_pfano_occurrence_max_four_with_two_external
    (external : Fin 3 → ℕ)
    (h_external : ∀ j : Fin 3, external j ≤ 2) :
    ∀ j : Fin 3, pfanoSlotOccurrencesAY ⟨j.val, by omega⟩ + external j ≤ 4 := by
  intro j
  have h_local := groupAY_pfano_occurrence_counts.1 j
  have h_ext := h_external j
  omega

def pfanoSlotSetAY (cl : Fin 3 → Fin 7) : Finset (Fin 7) :=
  Finset.univ.filter (fun j => ∃ i : Fin 3, cl i = j)

theorem groupAY_pfano_slot_pair_linear :
    ∀ i j : Fin 6, i ≠ j →
      ((pfanoSlotSetAY (pfanoSlotClausesAY.get i)) ∩
        (pfanoSlotSetAY (pfanoSlotClausesAY.get j))).card ≤ 1 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [pfanoSlotSetAY, pfanoSlotClausesAY] <;> decide

theorem groupAY_gadget_clause_first_coordinate
    {n : ℕ} {v : Fin n} {cl : Fin 3 → Fin n × Fin 7}
    (hcl : cl ∈ pfanoClausesAY v) :
    ∀ i : Fin 3, (cl i).1 = v := by
  simp [pfanoClausesAY] at hcl
  rcases hcl with hcl | hcl | hcl | hcl | hcl | hcl
  · subst cl; intro i; fin_cases i <;> rfl
  · subst cl; intro i; fin_cases i <;> rfl
  · subst cl; intro i; fin_cases i <;> rfl
  · subst cl; intro i; fin_cases i <;> rfl
  · subst cl; intro i; fin_cases i <;> rfl
  · subst cl; intro i; fin_cases i <;> rfl

theorem groupAY_cross_gadget_clauses_disjoint
    {n : ℕ} {v w : Fin n} (hvw : v ≠ w)
    {cl₁ cl₂ : Fin 3 → Fin n × Fin 7}
    (h₁ : cl₁ ∈ pfanoClausesAY v) (h₂ : cl₂ ∈ pfanoClausesAY w) :
    ∀ i j : Fin 3, cl₁ i ≠ cl₂ j := by
  intro i j heq
  have hfirst : (cl₁ i).1 = (cl₂ j).1 := congrArg Prod.fst heq
  rw [groupAY_gadget_clause_first_coordinate h₁ i,
    groupAY_gadget_clause_first_coordinate h₂ j] at hfirst
  exact hvw hfirst
