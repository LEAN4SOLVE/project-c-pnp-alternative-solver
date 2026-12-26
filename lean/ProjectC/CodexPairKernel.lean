import ProjectC
import Mathlib.Data.Fintype.BigOperators

noncomputable section
open scoped BigOperators

/-! Generic private-column lemma behind the pair-cancellation observation.

If every row owns a column on which it has coefficient one and every other row
has coefficient zero, then the left kernel is zero in every commutative ring
and every characteristic.  A proper linear 3-uniform clause family supplies
such a private pair column by choosing any pair inside each clause. -/

theorem left_kernel_zero_of_private_columns
    {I K R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    (A : I → K → R) (privateColumn : I → K)
    (h_self : ∀ i, A i (privateColumn i) = 1)
    (h_other : ∀ i j, i ≠ j → A j (privateColumn i) = 0)
    (w : I → R)
    (h_kernel : ∀ k, ∑ i : I, w i * A i k = 0) :
    ∀ i, w i = 0 := by
  intro i
  have hcol := h_kernel (privateColumn i)
  have hsum : (∑ j : I, w j * A j (privateColumn i)) =
      w i * A i (privateColumn i) := by
    apply Finset.sum_eq_single i
    intro j hj hji
    rw [h_other i j (Ne.symm hji), mul_zero]
    intro hi
    exact False.elim (hi (Finset.mem_univ i))
  rw [hsum, h_self i, mul_one] at hcol
  exact hcol

theorem private_pair_kernel_mechanism_is_characteristic_independent
    {I K R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    (A : I → K → R) (privateColumn : I → K)
    (h_self : ∀ i, A i (privateColumn i) = 1)
    (h_other : ∀ i j, i ≠ j → A j (privateColumn i) = 0) :
    ∀ w : I → R, (∀ k, ∑ i : I, w i * A i k = 0) → ∀ i, w i = 0 := by
  intro w h_kernel
  exact left_kernel_zero_of_private_columns A privateColumn h_self h_other w h_kernel
