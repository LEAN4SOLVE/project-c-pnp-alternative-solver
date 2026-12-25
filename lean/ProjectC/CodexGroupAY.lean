import ProjectC
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

noncomputable section

/-! Concrete global clause-list and sparse-row carriers.  These are exact
finite-list statements; they do not assert that the list is the image of a
particular NP reduction unless the source hypotheses are supplied. -/

def pfanoClausesAY {n : ℕ} (v : Fin n) : List (Fin 3 → Fin n × Fin 7) :=
  [ ![(v, 0), (v, 3), (v, 4)],
    ![(v, 0), (v, 5), (v, 6)],
    ![(v, 1), (v, 3), (v, 5)],
    ![(v, 1), (v, 4), (v, 6)],
    ![(v, 2), (v, 3), (v, 6)],
    ![(v, 2), (v, 4), (v, 5)] ]

def liftedSourceAY {n k : ℕ} (T : Fin k → Fin 3 → Fin n)
    (occTerm : Fin k → Fin 3 → Fin 3) : List (Fin 3 → Fin n × Fin 7) :=
  (List.finRange k).map (fun t => fun i => (T t i, ⟨(occTerm t i).val, by omega⟩))

def allGadgetsAY (n : ℕ) : List (Fin 3 → Fin n × Fin 7) :=
  (List.finRange n).flatMap pfanoClausesAY

theorem groupAY_pfano_gadget_clause_proper
    {n : ℕ} (v : Fin n) :
    ∀ cl ∈ pfanoClausesAY v, Function.Injective cl := by
  intro cl hcl
  simp [pfanoClausesAY] at hcl
  rcases hcl with hcl | hcl | hcl | hcl | hcl | hcl
  · subst cl; intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · subst cl; intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · subst cl; intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · subst cl; intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · subst cl; intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · subst cl; intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

def globalCompiledClausesAY {n k : ℕ} (T : Fin k → Fin 3 → Fin n)
    (occTerm : Fin k → Fin 3 → Fin 3) : List (Fin 3 → Fin n × Fin 7) :=
  liftedSourceAY T occTerm ++ allGadgetsAY n

theorem groupAY_global_compiled_clause_length
    {n k : ℕ} (T : Fin k → Fin 3 → Fin n)
    (occTerm : Fin k → Fin 3 → Fin 3) :
    (globalCompiledClausesAY T occTerm).length = k + 6 * n := by
  unfold globalCompiledClausesAY liftedSourceAY allGadgetsAY
  rw [List.length_append, List.length_map, List.length_finRange,
    List.length_flatMap]
  have h : ((List.finRange n).map (fun v => (pfanoClausesAY v).length)).sum = 6 * n := by
    have heq : (List.finRange n).map (fun _ => 6) = List.replicate n 6 := by
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        simp
    simpa [pfanoClausesAY, heq, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
  omega

theorem groupAY_global_compiled_clauses_proper
    {n k : ℕ} (T : Fin k → Fin 3 → Fin n)
    (occTerm : Fin k → Fin 3 → Fin 3)
    (h_src : ∀ t : Fin k, Function.Injective (T t)) :
    ∀ cl ∈ globalCompiledClausesAY T occTerm, Function.Injective cl := by
  intro cl hcl
  unfold globalCompiledClausesAY at hcl
  rcases List.mem_append.mp hcl with hsrc | hgad
  · unfold liftedSourceAY at hsrc
    rcases List.mem_map.mp hsrc with ⟨t, ht, rfl⟩
    intro i j hij
    have hfst : T t i = T t j := congrArg Prod.fst hij
    exact h_src t hfst
  · unfold allGadgetsAY at hgad
    rcases List.mem_flatMap.mp hgad with ⟨v, hv, hmem⟩
    exact groupAY_pfano_gadget_clause_proper v cl hmem

theorem groupAY_immutable_csr_nnz_bound
    (R : ℕ) (rowLen : Fin R → ℕ) (h : ∀ r, rowLen r ≤ 7) :
    ∑ r : Fin R, rowLen r ≤ 7 * R := by
  calc
    ∑ r : Fin R, rowLen r ≤ ∑ _r : Fin R, 7 := Finset.sum_le_sum (fun r _ => h r)
    _ = 7 * R := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        Nat.mul_comm]
