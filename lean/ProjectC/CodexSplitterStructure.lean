import ProjectC

/-!
Concrete structural bookkeeping for the punctured-Fano splitter.  The local
semantic projection is in `CodexPuncturedFano`; this file records the separate
properness/linearity and occurrence-accounting carriers needed by a global
strict-DEG4 construction.
-/

def pfClauses : Fin 6 → Finset (Fin 7)
  | 0 => {0, 1, 2}
  | 1 => {0, 3, 4}
  | 2 => {5, 1, 3}
  | 3 => {5, 2, 4}
  | 4 => {6, 1, 4}
  | 5 => {6, 2, 3}

theorem punctured_fano_splitter_each_clause_is_proper :
    ∀ i : Fin 6, (pfClauses i).card = 3 := by
  intro i
  fin_cases i <;> decide

theorem punctured_fano_splitter_is_linear :
    ∀ i j : Fin 6, i ≠ j → (pfClauses i ∩ pfClauses j).card ≤ 1 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

theorem punctured_fano_splitter_accounting :
    (7 - 1 = 6) ∧ (6 * 3 = 18) ∧ (6 * 1 = 6) := by decide

theorem three_way_occurrence_partition_at_most_two
    (d : ℕ) (hd : d ≤ 6) :
    ∃ a b c : ℕ, a ≤ 2 ∧ b ≤ 2 ∧ c ≤ 2 ∧ a + b + c = d := by
  interval_cases d <;>
    first
    | exact ⟨0, 0, 0, by omega, by omega, by omega, by omega⟩
    | exact ⟨1, 0, 0, by omega, by omega, by omega, by omega⟩
    | exact ⟨2, 0, 0, by omega, by omega, by omega, by omega⟩
    | exact ⟨2, 1, 0, by omega, by omega, by omega, by omega⟩
    | exact ⟨2, 2, 0, by omega, by omega, by omega, by omega⟩
    | exact ⟨2, 2, 1, by omega, by omega, by omega, by omega⟩
    | exact ⟨2, 2, 2, by omega, by omega, by omega, by omega⟩

theorem split_terminal_degree_le_four
    (externalOccurrences : ℕ) (h : externalOccurrences ≤ 2) :
    externalOccurrences + 2 ≤ 4 := by omega
