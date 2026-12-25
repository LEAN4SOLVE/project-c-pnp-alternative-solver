import ProjectC
import ProjectC.CodexIdealBridge
import ProjectC.CodexPuncturedFanoMap

noncomputable section

/-!
Concrete ideal-level continuation of the punctured-Fano generator-map proof.

`CodexPuncturedFanoMap` proves that every one of the six source clause
polynomials maps to zero under the explicit affine Boolean substitution.  The
two theorems below package that pointwise result as an `Ideal.map` containment
and then expose the exact refutation-transfer consequence: if the six source
generators generated `1`, their image would put `1` in the zero ideal of the
target function ring, which is impossible.  This is a carrier theorem, not a
claim that every source instance has a refutation.
-/

theorem punctured_fano_map_span_le_zero_ideal :
    Ideal.map mapF7 (Ideal.span (Set.range mapPfGens)) ≤
      (⊥ : Ideal MapBooleanTarget) := by
  exact codex_map_span_le_of_generator_images
    mapF7 mapPfGens (⊥ : Ideal MapBooleanTarget) (by
      intro i
      rw [punctured_fano_polynomial_generator_map_zero]
      exact Ideal.zero_mem _)

theorem punctured_fano_source_one_mem_span_is_impossible
    (h_one : (1 : MvPolynomial (Fin 7) (ZMod 2)) ∈
      Ideal.span (Set.range mapPfGens)) : False := by
  have h_target : (1 : MapBooleanTarget) ∈ (⊥ : Ideal MapBooleanTarget) :=
    codex_ideal_one_mem_transfer mapF7 (⊥ : Ideal MapBooleanTarget)
      (Ideal.span (Set.range mapPfGens))
      (punctured_fano_map_span_le_zero_ideal) h_one
  have h_eq : (1 : MapBooleanTarget) = 0 := by
    simpa using h_target
  exact one_ne_zero h_eq

