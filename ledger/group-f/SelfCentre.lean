import Mathlib.Tactic

/-! A complementary pair always contributes one disagreement if the centre
asks for the same sign twice. Pairing a symmetry-balanced unsatisfiable core
with complementary copies makes distance optimality automatic. -/
namespace SelfCentre
variable {ι : Type*} [Fintype ι]

theorem constant_distance (centre y mate : ι → ℝ) (opp : ∀ i, mate i = -y i) :
    ∑ i, ((1-centre i*y i)/2 + (1-centre i*mate i)/2) = (Fintype.card ι : ℝ) := by
  calc _ = ∑ _i : ι, (1:ℝ) := Finset.sum_congr rfl (fun i _ => by rw [opp]; ring)
       _ = _ := by simp

theorem odd_K4 (a b c d e f : Bool) :
    ¬((a ^^ b ^^ c) = true ∧ (a ^^ d ^^ e) = false ∧
      (b ^^ d ^^ f) = false ∧ (c ^^ e ^^ f) = false) := by decide +revert

/-- A finite list of points with its pointwise negative has zero average in
the selected coordinate. Permutation invariance proves the same fact for a group orbit. -/
theorem orbit_cancels (g : ι ≃ ι) (coord : ι → ℝ) (opposite : ∀ i, coord (g i) = -coord i) :
    ∑ i, coord i = 0 := by
  have h := Equiv.sum_comp g coord
  simp_rw [opposite] at h
  rw [Finset.sum_neg_distrib] at h
  linarith

#print axioms constant_distance
#print axioms odd_K4
#print axioms orbit_cancels
end SelfCentre
