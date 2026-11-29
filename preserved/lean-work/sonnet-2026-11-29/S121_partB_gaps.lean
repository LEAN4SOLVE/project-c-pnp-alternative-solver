/-! # §121  [Sonnet 2026-11-29T00:30:00Z]  ASI PART B (LAYER 43 PART 2, Q41-Q90, layer43_thm13..30) — the real-model gaps.
  Part B was already preserved (preserved/ASI_Answer_GroupB.md = preserved/ASI_NP_Answers_Part_B.md); its eighteen offered theorems
  are compiled in §82 with the ASI's own bodies and their model-level counterparts are in §83 and §84.  Three questions still lacked a
  statement about the real objects: Q54 (clamped overshoot), Q65 (quantifier order) and Q77 (affine pivot reconstruction). -/
noncomputable section

section PartB121

/-- Q65 (quantifier faithfulness): the exponent must be uniform. With the exponent allowed to depend on `N`, even `N ^ N` is
bounded by a power of `N`; with a single exponent for all `N ≥ 2` it is not. -/
theorem s121_quantifier_order_matters :
    (∀ N : ℕ, 2 ≤ N → ∃ c : ℕ, N ^ N ≤ N ^ c) ∧ ¬ ∃ c : ℕ, ∀ N : ℕ, 2 ≤ N → N ^ N ≤ N ^ c := by
  refine ⟨fun N _ => ⟨N, le_rfl⟩, ?_⟩
  rintro ⟨c, hc⟩
  have h := hc (c + 2) (by omega)
  have h2 : (c + 2) ^ c < (c + 2) ^ (c + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
  exact absurd h (not_le.mpr h2)

/-- Q54: a clamped Euler step that moves a literal coordinate `u = q x` toward its satisfying wall never raises the literal defect
at any step size, and lands exactly on the wall (defect zero) whenever the raw step overshoots; the clause energy follows. -/
theorem s121_clamp_overshoot_clause_energy (u step d₂ d₃ : ℝ) (hu : u ≤ 1) (hs : 0 ≤ step)
    (h2 : 0 ≤ d₂) (h3 : 0 ≤ d₃) :
    (1 - min 1 (u + step)) / 2 * d₂ * d₃ ≤ (1 - u) / 2 * d₂ * d₃ ∧
    (1 ≤ u + step → (1 - min 1 (u + step)) / 2 * d₂ * d₃ = 0) := by
  have hm : u ≤ min 1 (u + step) := le_min hu (by linarith)
  have hd : (1 - min 1 (u + step)) / 2 ≤ (1 - u) / 2 := by linarith
  have hm1 : min 1 (u + step) ≤ 1 := min_le_left _ _
  refine ⟨?_, ?_⟩
  · have hnn : 0 ≤ (1 - min 1 (u + step)) / 2 := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd h2) h3
  · intro h
    rw [min_eq_left h]; ring

/-- Q77: a pivot row `x_piv = b ⊕ ⨁ M_j x_j` determines the pivot uniquely from the pinned free coordinates, over `GF(2)`, for any
number of free variables, with no clause touched. -/
theorem s121_affine_pivot_reconstruction {n : ℕ} (b : ZMod 2) (M x : Fin n → ZMod 2) :
    (b + ∑ j, M j * x j) + ∑ j, M j * x j = b ∧
    ∀ p : ZMod 2, p + ∑ j, M j * x j = b → p = b + ∑ j, M j * x j := by
  have hz : ∀ z : ZMod 2, z + z = 0 := fun z => by fin_cases z <;> decide
  refine ⟨by rw [add_assoc, hz, add_zero], ?_⟩
  intro p hp
  calc p = (p + ∑ j, M j * x j) + ∑ j, M j * x j := by rw [add_assoc, hz, add_zero]
    _ = b + ∑ j, M j * x j := by rw [hp]

end PartB121

end
