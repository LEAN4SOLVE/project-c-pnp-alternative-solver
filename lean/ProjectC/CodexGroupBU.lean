import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import ProjectC.CodexGroupBS

noncomputable section
open MvPolynomial

namespace ProjectC

/-! The named Boolean squarefree quotient.  This is the correct carrier for
the `Nat.lor` certificate: ordinary MvPolynomial multiplication is not being
silently identified with squarefree multiplication. -/

def boolIdemIdeal (n : ℕ) : Ideal (MvPolynomial (Fin n) (ZMod 2)) :=
  Ideal.span (Set.range (fun i : Fin n =>
    (X i : MvPolynomial (Fin n) (ZMod 2)) ^ 2 - X i))

abbrev BoolQuot (n : ℕ) := MvPolynomial (Fin n) (ZMod 2) ⧸ boolIdemIdeal n

def qX {n : ℕ} (i : Fin n) : BoolQuot n :=
  Ideal.Quotient.mk (boolIdemIdeal n) (X i)

theorem groupBU_thm1_named_boolQuot_generators_are_idempotent {n : ℕ}
    (i : Fin n) : qX i * qX i = qX i := by
  unfold qX
  rw [← map_mul, Ideal.Quotient.eq]
  have h_mem : (X i : MvPolynomial (Fin n) (ZMod 2)) ^ 2 - X i ∈ boolIdemIdeal n :=
    Ideal.subset_span ⟨i, rfl⟩
  simpa only [sq] using h_mem

def renameBoolQuot {n m : ℕ} (f : Fin n → Fin m) : BoolQuot n →+* BoolQuot m :=
  Ideal.Quotient.lift (boolIdemIdeal n)
    ((Ideal.Quotient.mk (boolIdemIdeal m)).comp (MvPolynomial.rename f).toRingHom)
    (by
      intro p hp
      change Ideal.Quotient.mk (boolIdemIdeal m) (MvPolynomial.rename f p) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have h_le : Ideal.map (MvPolynomial.rename f).toRingHom (boolIdemIdeal n) ≤
          boolIdemIdeal m := by
        unfold boolIdemIdeal
        rw [Ideal.map_span, Ideal.span_le]
        rintro y ⟨g, ⟨i, rfl⟩, rfl⟩
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_pow,
          rename_X]
        exact Ideal.subset_span ⟨f i, rfl⟩
      exact h_le (Ideal.mem_map_of_mem _ hp))

theorem groupBU_thm2_renameBoolQuot_maps_qX {n m : ℕ}
    (f : Fin n → Fin m) (i : Fin n) :
    renameBoolQuot f (qX i) = qX (f i) := by
  unfold renameBoolQuot qX
  simp

theorem groupBU_thm3_named_quotient_instantiates_maskProd_idempotence
    (g : Fin 22 → BoolQuot 22) (hg : ∀ i, g i * g i = g i)
    (a b : ℕ) :
    maskProdBS g (a ||| b) = maskProdBS g a * maskProdBS g b := by
  exact groupBS_thm7_mask_product_or_under_idempotence g hg a b

end ProjectC
