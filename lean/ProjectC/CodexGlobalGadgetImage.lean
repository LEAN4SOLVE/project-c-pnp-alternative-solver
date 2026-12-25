import ProjectC.CodexGroupBA
import ProjectC.CodexGroupBB

noncomputable section
open MvPolynomial
set_option maxHeartbeats 5000000

/-! The free-polynomial seam made explicit: the affine splitter image of a
punctured-Fano NAE polynomial is `X v + X v^2`, not zero in the unconstrained
MvPolynomial ring.  It becomes zero only after the Boolean idempotence
relation `X v^2 = X v` is supplied. -/

theorem globalPhiBA_punctured_fano_image_eq_linear_plus_square
    {n : ℕ} (v : Fin n) :
    globalPhiBA (naePolyBA (v, 0) (v, 3) (v, 4)) =
      X v + X v * X v := by
  unfold globalPhiBA naePolyBA globalPhiValBA
  simp [map_add, map_mul, map_one, aeval_X]
  ring_nf
  have h2 : (2 : MvPolynomial (Fin n) (ZMod 2)) = 0 := by
    change C (2 : ZMod 2) = 0
    have hz : (2 : ZMod 2) = 0 := by decide
    rw [hz]
    simp
  have h5 : (5 : MvPolynomial (Fin n) (ZMod 2)) = 1 := by
    change C (5 : ZMod 2) = 1
    have hz : (5 : ZMod 2) = 1 := by decide
    rw [hz]
    simp
  rw [h2, h5]
  simp only [zero_add, mul_one, mul_zero, add_zero]

theorem globalPhiBA_punctured_fano_image_vanishes_under_idempotence
    {n : ℕ} (v : Fin n)
    (h_idem : (X v : MvPolynomial (Fin n) (ZMod 2)) * X v = X v) :
    globalPhiBA (naePolyBA (v, 0) (v, 3) (v, 4)) =
      (0 : MvPolynomial (Fin n) (ZMod 2)) := by
  rw [globalPhiBA_punctured_fano_image_eq_linear_plus_square v, h_idem]
  have hzero : (X v : MvPolynomial (Fin n) (ZMod 2)) + X v = 0 := by
    exact groupBB_thm2_zmod2_polynomial_add_self (X v)
  exact hzero

theorem globalPhiBA_punctured_fano_second_image_eq_linear_plus_square
    {n : ℕ} (v : Fin n) :
    globalPhiBA (naePolyBA (v, 0) (v, 5) (v, 6)) =
      X v + X v * X v := by
  unfold globalPhiBA naePolyBA globalPhiValBA
  simp [map_add, map_mul, map_one, aeval_X]
  ring_nf
  have h4 : (4 : MvPolynomial (Fin n) (ZMod 2)) = 0 := by
    change C (4 : ZMod 2) = 0
    have hz : (4 : ZMod 2) = 0 := by decide
    rw [hz]
    simp
  have h7 : (7 : MvPolynomial (Fin n) (ZMod 2)) = 1 := by
    change C (7 : ZMod 2) = 1
    have hz : (7 : ZMod 2) = 1 := by decide
    rw [hz]
    simp
  have h3 : (3 : MvPolynomial (Fin n) (ZMod 2)) = 1 := by
    change C (3 : ZMod 2) = 1
    have hz : (3 : ZMod 2) = 1 := by decide
    rw [hz]
    simp
  rw [h4, h7, h3]
  simp only [zero_add, mul_one, mul_zero, add_zero]

theorem globalPhiBA_punctured_fano_second_image_vanishes_under_idempotence
    {n : ℕ} (v : Fin n)
    (h_idem : (X v : MvPolynomial (Fin n) (ZMod 2)) * X v = X v) :
    globalPhiBA (naePolyBA (v, 0) (v, 5) (v, 6)) =
      (0 : MvPolynomial (Fin n) (ZMod 2)) := by
  rw [globalPhiBA_punctured_fano_second_image_eq_linear_plus_square v, h_idem]
  exact groupBB_thm2_zmod2_polynomial_add_self (X v)

theorem globalPhiBA_punctured_fano_third_image_eq_linear_plus_square
    {n : ℕ} (v : Fin n) :
    globalPhiBA (naePolyBA (v, 1) (v, 4) (v, 6)) =
      X v + X v * X v := by
  unfold globalPhiBA naePolyBA globalPhiValBA
  simp [map_add, map_mul, map_one, aeval_X]
  ring_nf
  have h2 : (2 : MvPolynomial (Fin n) (ZMod 2)) = 0 := by
    change C (2 : ZMod 2) = 0
    have hz : (2 : ZMod 2) = 0 := by decide
    rw [hz]
    simp
  have h5 : (5 : MvPolynomial (Fin n) (ZMod 2)) = 1 := by
    change C (5 : ZMod 2) = 1
    have hz : (5 : ZMod 2) = 1 := by decide
    rw [hz]
    simp
  have h3 : (3 : MvPolynomial (Fin n) (ZMod 2)) = 1 := by
    change C (3 : ZMod 2) = 1
    have hz : (3 : ZMod 2) = 1 := by decide
    rw [hz]
    simp
  rw [h2, h5, h3]
  simp only [zero_add, mul_one, mul_zero, add_zero]

theorem globalPhiBA_punctured_fano_all_six_vanish_under_idempotence
    {n : ℕ} (v : Fin n)
    (h_idem : (X v : MvPolynomial (Fin n) (ZMod 2)) * X v = X v) :
    globalPhiBA (naePolyBA (v, 0) (v, 3) (v, 4)) = 0 ∧
    globalPhiBA (naePolyBA (v, 0) (v, 5) (v, 6)) = 0 ∧
    globalPhiBA (naePolyBA (v, 1) (v, 3) (v, 5)) = 0 ∧
    globalPhiBA (naePolyBA (v, 1) (v, 4) (v, 6)) = 0 ∧
    globalPhiBA (naePolyBA (v, 2) (v, 3) (v, 6)) = 0 ∧
    globalPhiBA (naePolyBA (v, 2) (v, 4) (v, 5)) = 0 := by
  have hA := globalPhiBA_punctured_fano_image_vanishes_under_idempotence v h_idem
  have hB := globalPhiBA_punctured_fano_second_image_vanishes_under_idempotence v h_idem
  have hC : globalPhiBA (naePolyBA (v, 1) (v, 4) (v, 6)) = 0 := by
    rw [globalPhiBA_punctured_fano_third_image_eq_linear_plus_square v, h_idem]
    exact groupBB_thm2_zmod2_polynomial_add_self (X v)
  have h23 : globalPhiBA (naePolyBA (v, 1) (v, 3) (v, 5)) =
      globalPhiBA (naePolyBA (v, 0) (v, 5) (v, 6)) := by
    simp [globalPhiBA, naePolyBA, globalPhiValBA]
  have h45 : globalPhiBA (naePolyBA (v, 2) (v, 3) (v, 6)) =
      globalPhiBA (naePolyBA (v, 0) (v, 5) (v, 6)) := by
    simp [globalPhiBA, naePolyBA, globalPhiValBA]
  have h56 : globalPhiBA (naePolyBA (v, 2) (v, 4) (v, 5)) =
      globalPhiBA (naePolyBA (v, 1) (v, 4) (v, 6)) := by
    simp [globalPhiBA, naePolyBA, globalPhiValBA]
  exact ⟨hA, hB, h23 ▸ hB, hC, h45 ▸ hB, h56 ▸ hC⟩
