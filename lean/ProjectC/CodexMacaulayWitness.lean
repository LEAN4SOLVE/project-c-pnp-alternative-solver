import ProjectC
import Mathlib.Algebra.MvPolynomial.Degrees

noncomputable section
open MvPolynomial

/-! A finite-list Macaulay witness carrier.  The degree bound is stated in the
standard safe form `deg(multiplier)+deg(generator) ≤ d`; this avoids silently
replacing a bounded-degree span by an unrestricted ideal membership claim. -/

def MacaulayWitness {α ι : Type*} (gens : ι → MvPolynomial α ℚ)
    (d : ℕ) (p : MvPolynomial α ℚ) : Prop :=
  ∃ terms : List (ι × MvPolynomial α ℚ),
    p = (terms.map (fun t => t.2 * gens t.1)).sum ∧
    ∀ t ∈ terms, t.2.totalDegree + (gens t.1).totalDegree ≤ d

theorem map_macaulay_witness_degree_nonincrease
    {α β ι : Type*}
    (φ : MvPolynomial β ℚ →ₐ[ℚ] MvPolynomial α ℚ)
    (gensβ : ι → MvPolynomial β ℚ)
    (gensα : ι → MvPolynomial α ℚ)
    (hgen : ∀ i, φ (gensβ i) = gensα i)
    (hdeg : ∀ q, (φ q).totalDegree ≤ q.totalDegree)
    {d : ℕ} {p : MvPolynomial β ℚ}
    (hp : MacaulayWitness gensβ d p) :
    MacaulayWitness gensα d (φ p) := by
  rcases hp with ⟨terms, hsum, hbound⟩
  refine ⟨terms.map (fun t => (t.1, φ t.2)), ?_, ?_⟩
  · rw [hsum]
    have hmap : ∀ xs : List (MvPolynomial β ℚ),
        φ xs.sum = (xs.map φ).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih => simp [ih, map_add]
    rw [hmap]
    simp only [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    simp only [Function.comp_apply, map_mul]
    rw [hgen]
  · intro t ht
    rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
    have hu_bound := hbound u hu
    have hmul := totalDegree_mul (φ u.2) (gensα u.1)
    calc
      (φ u.2).totalDegree + (gensα u.1).totalDegree
          ≤ u.2.totalDegree + (gensβ u.1).totalDegree := by
            exact Nat.add_le_add (hdeg u.2) (by
              rw [← hgen u.1]
              exact hdeg (gensβ u.1))
      _ ≤ d := hu_bound

theorem macaulay_witness_zero
    {α ι : Type*} (gens : ι → MvPolynomial α ℚ) (d : ℕ) :
    MacaulayWitness gens d 0 := by
  refine ⟨[], by simp, by simp⟩
