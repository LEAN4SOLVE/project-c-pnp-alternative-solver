import ProjectC

noncomputable section
open scoped BigOperators

/-! Matrix-level soundness of a verified dual certificate over `ZMod 2`.
This is the Lean bridge from a Rust `Mᵀ y = e₀` receipt to UNSAT; discovery
and bounded-degree row provenance remain separate premises. -/

theorem verified_dual_certificate_sound_zmod2
    {R C : Type*} [Fintype R] [Fintype C]
    [DecidableEq R] [DecidableEq C]
    (M : R → C → ZMod 2) (y : R → ZMod 2) (evalM : C → ZMod 2)
    (c₀ : C)
    (h_rows : ∀ r : R, ∑ c : C, M r c * evalM c = 0)
    (h_dual : ∀ c : C, ∑ r : R, M r c * y r = if c = c₀ then 1 else 0)
    (h_const : evalM c₀ = 1) :
    False := by
  have h_zero : ∑ r : R, ∑ c : C, y r * M r c * evalM c = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    calc
      (∑ c : C, y r * M r c * evalM c) =
          y r * (∑ c : C, M r c * evalM c) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro c hc
            ring
      _ = 0 := by rw [h_rows r, mul_zero]
  have h_swap :
      (∑ r : R, ∑ c : C, y r * M r c * evalM c) =
        ∑ c : C, (∑ r : R, y r * M r c) * evalM c := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c hc
    rw [Finset.sum_mul]
  have h_one : ∑ c : C, (∑ r : R, y r * M r c) * evalM c = 1 := by
    calc
      (∑ c : C, (∑ r : R, y r * M r c) * evalM c) =
          ∑ c : C, (if c = c₀ then 1 else 0) * evalM c := by
            apply Finset.sum_congr rfl
            intro c hc
            rw [← h_dual c]
            congr 1
            apply Finset.sum_congr rfl
            intro r hr
            ring
      _ = 1 := by simp [h_const]
  have h_contra : (1 : ZMod 2) = 0 := by
    calc
      (1 : ZMod 2) = ∑ c : C, (∑ r : R, y r * M r c) * evalM c := h_one.symm
      _ = ∑ r : R, ∑ c : C, y r * M r c * evalM c := h_swap.symm
      _ = 0 := h_zero
  exact one_ne_zero h_contra
