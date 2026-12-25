import ProjectC
import Mathlib.Algebra.MvPolynomial.Degrees

noncomputable section
open MvPolynomial

/-!
Object-level degree carrier for the unsigned NAE-3 clause polynomial over
`ZMod 2`.  It makes the generator-degree premise of the degree-filtered
substitution theorem explicit instead of leaving it as a prose convention.
-/

def naePolynomial {α : Type*} (c : Fin 3 → α) : MvPolynomial α (ZMod 2) :=
  MvPolynomial.C 1 + MvPolynomial.X (c 0) + MvPolynomial.X (c 1) +
    MvPolynomial.X (c 2) + MvPolynomial.X (c 0) * MvPolynomial.X (c 1) +
    MvPolynomial.X (c 1) * MvPolynomial.X (c 2) +
    MvPolynomial.X (c 0) * MvPolynomial.X (c 2)

def naePolynomialTerm {α : Type*} (c : Fin 3 → α) : Fin 7 → MvPolynomial α (ZMod 2)
  | 0 => MvPolynomial.C 1
  | 1 => MvPolynomial.X (c 0)
  | 2 => MvPolynomial.X (c 1)
  | 3 => MvPolynomial.X (c 2)
  | 4 => MvPolynomial.X (c 0) * MvPolynomial.X (c 1)
  | 5 => MvPolynomial.X (c 1) * MvPolynomial.X (c 2)
  | 6 => MvPolynomial.X (c 0) * MvPolynomial.X (c 2)

theorem nae_polynomial_term_degree_le_two
    {α : Type*} (c : Fin 3 → α) (i : Fin 7) :
    (naePolynomialTerm c i).totalDegree ≤ 2 := by
  fin_cases i
  · simp [naePolynomialTerm]
  · simp [naePolynomialTerm]
  · simp [naePolynomialTerm]
  · simp [naePolynomialTerm]
  · calc
      (naePolynomialTerm c 4).totalDegree ≤
          (MvPolynomial.X (c 0)).totalDegree +
            (MvPolynomial.X (c 1)).totalDegree := by
        simpa [naePolynomialTerm] using
          (MvPolynomial.totalDegree_mul (MvPolynomial.X (c 0)) (MvPolynomial.X (c 1)))
      _ = 1 + 1 := by simp
      _ ≤ 2 := by omega
  · calc
      (naePolynomialTerm c 5).totalDegree ≤
          (MvPolynomial.X (c 1)).totalDegree +
            (MvPolynomial.X (c 2)).totalDegree := by
        simpa [naePolynomialTerm] using
          (MvPolynomial.totalDegree_mul (MvPolynomial.X (c 1)) (MvPolynomial.X (c 2)))
      _ = 1 + 1 := by simp
      _ ≤ 2 := by omega
  · calc
      (naePolynomialTerm c 6).totalDegree ≤
          (MvPolynomial.X (c 0)).totalDegree +
            (MvPolynomial.X (c 2)).totalDegree := by
        simpa [naePolynomialTerm] using
          (MvPolynomial.totalDegree_mul (MvPolynomial.X (c 0)) (MvPolynomial.X (c 2)))
      _ = 1 + 1 := by simp
      _ ≤ 2 := by omega

theorem nae_polynomial_is_term_sum
    {α : Type*} (c : Fin 3 → α) :
    naePolynomial c = ∑ i : Fin 7, naePolynomialTerm c i := by
  simp [naePolynomial, naePolynomialTerm, Fin.sum_univ_succ,
    add_assoc, add_left_comm, add_comm]

theorem nae_polynomial_degree_le_two
    {α : Type*} (c : Fin 3 → α) :
    (naePolynomial c).totalDegree ≤ 2 := by
  rw [nae_polynomial_is_term_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  exact nae_polynomial_term_degree_le_two c i

theorem renamed_nae_polynomial_degree_le_two
    {α β : Type*} (collapse : β → α) (c : Fin 3 → β) :
    (MvPolynomial.rename collapse (naePolynomial c)).totalDegree ≤ 2 := by
  exact (MvPolynomial.totalDegree_rename_le collapse (naePolynomial c)).trans
    (nae_polynomial_degree_le_two c)

theorem renamed_nae_formula_generators_degree_le_two
    {α β : Type*} (collapse : β → α) (source : List (Fin 3 → β)) :
    ∀ c ∈ source,
      (MvPolynomial.rename collapse (naePolynomial c)).totalDegree ≤ 2 := by
  intro c hc
  exact renamed_nae_polynomial_degree_le_two collapse c
