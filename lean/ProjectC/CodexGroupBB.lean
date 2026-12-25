import ProjectC
import ProjectC.CodexIdealBridge
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.ZMod.Basic

noncomputable section

theorem groupBB_thm1_global_ideal_map_transfer
    {R S : Type*} [CommRing R] [CommRing S]
    (f : S →+* R) (gens : Set S) (I : Ideal R)
    (hgens : ∀ g ∈ gens, f g ∈ I) :
    Ideal.map f (Ideal.span gens) ≤ I ∧
      ((1 : S) ∈ Ideal.span gens → (1 : R) ∈ I) := by
  have hle : Ideal.map f (Ideal.span gens) ≤ I := by
    rw [Ideal.map_le_iff_le_comap]
    exact Ideal.span_le.2 (by intro g hg; exact hgens g hg)
  refine ⟨hle, ?_⟩
  intro h1
  have hm : f (1 : S) ∈ Ideal.map f (Ideal.span gens) := Ideal.mem_map_of_mem f h1
  have hi := hle hm
  simpa using hi

theorem groupBB_thm2_zmod2_polynomial_add_self
    {α : Type*} (P : MvPolynomial α (ZMod 2)) : P + P = 0 := by
  have htwo : (2 : MvPolynomial α (ZMod 2)) = 0 := by
    have hz : (2 : ZMod 2) = 0 := by decide
    rw [← map_ofNat (MvPolynomial.C : ZMod 2 →+* MvPolynomial α (ZMod 2)) 2,
      hz, map_zero]
  calc
    P + P = 2 * P := by ring
    _ = 0 * P := by rw [htwo]
    _ = 0 := zero_mul _
