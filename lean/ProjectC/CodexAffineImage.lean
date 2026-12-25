import ProjectC
import Mathlib.Algebra.MvPolynomial.Degrees
noncomputable section
open MvPolynomial

def affineImage {α β : Type*} (collapse : β → α) (offset : β → Bool) (v : β) :
    MvPolynomial α ℚ :=
  C (if offset v then 1 else 0) + X (collapse v)

theorem affine_image_degree_le_one
    {α β : Type*} (collapse : β → α) (offset : β → Bool) (v : β) :
    (affineImage collapse offset v).totalDegree ≤ 1 := by
  unfold affineImage
  have hC : (C (if offset v then (1 : ℚ) else 0) : MvPolynomial α ℚ).totalDegree = 0 :=
    totalDegree_C _
  have hX : (X (collapse v) : MvPolynomial α ℚ).totalDegree = 1 :=
    totalDegree_X _
  calc
    (C (if offset v then (1 : ℚ) else 0) + X (collapse v)).totalDegree ≤
        max (C (if offset v then (1 : ℚ) else 0)).totalDegree (X (collapse v)).totalDegree :=
      totalDegree_add _ _
    _ = 1 := by rw [hC, hX]; simp

theorem punctured_fano_affine_images_are_degree_at_most_one
    {α : Type*} (x : α) :
    (X x : MvPolynomial α ℚ).totalDegree = 1 ∧
    ((C (1 : ℚ) : MvPolynomial α ℚ) + (X x : MvPolynomial α ℚ)).totalDegree ≤ 1 := by
  constructor
  · exact totalDegree_X _
  · exact le_trans (totalDegree_add _ _) (by simp)
