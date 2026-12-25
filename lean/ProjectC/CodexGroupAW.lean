import ProjectC
import ProjectC.CodexIdealBridge
import Mathlib.Data.Fintype.BigOperators

noncomputable section

/-! Audited algebraic/runtime carriers from the AW handoff.  These theorems
separate exact span/degree facts from the still-open completeness claim. -/

theorem groupAW_global_ring_homomorphism_refutation_transfer
    {Rcomp Rsrc : Type*} [CommRing Rcomp] [CommRing Rsrc]
    (Φ : Rcomp →+* Rsrc) {ks kg : ℕ}
    (ms gs : Fin ks → Rcomp) (mg gg : Fin kg → Rcomp)
    (hvanish : ∀ j : Fin kg, Φ (gg j) = 0)
    (href : (∑ i : Fin ks, ms i * gs i) + (∑ j : Fin kg, mg j * gg j) = 1) :
    ∑ i : Fin ks, Φ (ms i) * Φ (gs i) = 1 := by
  have h := congrArg Φ href
  rw [map_add, map_one, map_sum, map_sum] at h
  have hz : ∑ j : Fin kg, Φ (mg j * gg j) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [map_mul, hvanish j, mul_zero]
  rw [hz, add_zero] at h
  simpa only [map_mul] using h

theorem groupAW_degree_nonincrease_transfer
    {ι : Type*} (degSource degCompiled : ι → ℕ) (d : ℕ)
    (hmono : ∀ i, degSource i ≤ degCompiled i)
    (hbound : ∀ i, degCompiled i ≤ d) :
    ∀ i, degSource i ≤ d := by
  intro i
  exact le_trans (hmono i) (hbound i)

theorem groupAW_pivot_uniqueness_caps_basis_size
    (used C : ℕ) (leadOf : Fin used → Fin C)
    (hinj : Function.Injective leadOf) : used ≤ C := by
  have h := Fintype.card_le_of_injective leadOf hinj
  simpa only [Fintype.card_fin] using h

theorem groupAW_degree_ceiling_or_unbounded
    (minDeg : ℕ → ℕ) :
    (∃ d₀, ∀ n, minDeg n ≤ d₀) ∨ (∀ d₀, ∃ n, d₀ < minDeg n) := by
  by_cases h : ∃ d₀, ∀ n, minDeg n ≤ d₀
  · exact Or.inl h
  · right
    push_neg at h
    exact h
