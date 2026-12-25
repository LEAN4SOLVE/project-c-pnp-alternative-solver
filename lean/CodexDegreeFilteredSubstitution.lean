import ProjectC
import ProjectC.CodexIdealBridge
import Mathlib.Algebra.MvPolynomial.Degrees

noncomputable section
open MvPolynomial

 def collapseSubstitution {α β : Type*} (collapse : β → α) :
    MvPolynomial β ℚ →ₐ[ℚ] MvPolynomial α ℚ :=
  MvPolynomial.rename collapse

theorem collapse_substitution_variable
    {α β : Type*} (collapse : β → α) (v : β) :
    collapseSubstitution collapse (X v) = X (collapse v) := by
  simp [collapseSubstitution]

theorem collapse_substitution_variable_degree_one
    {α β : Type*} (collapse : β → α) (v : β) :
    (collapseSubstitution collapse (X v)).totalDegree = 1 := by
  rw [collapse_substitution_variable]
  exact totalDegree_X _

theorem collapse_substitution_degree_nonincreasing
    {α β : Type*} (collapse : β → α) (p : MvPolynomial β ℚ) :
    (collapseSubstitution collapse p).totalDegree ≤ p.totalDegree := by
  exact totalDegree_rename_le collapse p

theorem collapse_substitution_refutation_transfer
    {α β ι : Type*}
    (collapse : β → α)
    (gens : ι → MvPolynomial β ℚ)
    (I : Ideal (MvPolynomial α ℚ))
    (hgen : ∀ i, collapseSubstitution collapse (gens i) ∈ I)
    (h_one : (1 : MvPolynomial β ℚ) ∈ Ideal.span (Set.range gens)) :
    (1 : MvPolynomial α ℚ) ∈ I := by
  exact codex_span_refutation_transfer
    (collapseSubstitution collapse).toRingHom gens I hgen h_one

theorem collapse_substitution_degree_d_transfer_hypothesis
    {α β ι : Type*}
    (collapse : β → α)
    (gens : ι → MvPolynomial β ℚ)
    (I : Ideal (MvPolynomial α ℚ))
    (d : ℕ)
    (h_degree : ∀ i, (gens i).totalDegree ≤ d)
    (hgen : ∀ i, collapseSubstitution collapse (gens i) ∈ I)
    (h_one : (1 : MvPolynomial β ℚ) ∈ Ideal.span (Set.range gens)) :
    (1 : MvPolynomial α ℚ) ∈ I ∧
      (∀ i, (collapseSubstitution collapse (gens i)).totalDegree ≤ d) := by
  refine ⟨collapse_substitution_refutation_transfer collapse gens I hgen h_one, ?_⟩
  intro i
  exact le_trans (collapse_substitution_degree_nonincreasing collapse (gens i)) (h_degree i)
