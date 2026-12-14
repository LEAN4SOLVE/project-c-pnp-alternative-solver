import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

noncomputable section
open Real

def cNAEZ (b₀ b₁ b₂ : Bool) : Bool := (b₀ != b₁) || (b₁ != b₂)

theorem groupZ_thm1_s03_s04_s34_nae3_violation_factors_into_two_affine_f2_terms_and_annihilates
    (x₁ x₂ x₃ : Bool) :
    (!cNAEZ x₁ x₂ x₃) = ((!(x₁ ^^ x₂)) && (!(x₂ ^^ x₃))) ∧
    ((x₁ ^^ x₂) && (!cNAEZ x₁ x₂ x₃)) = false ∧
    ((x₂ ^^ x₃) && (!cNAEZ x₁ x₂ x₃)) = false := by
  refine ⟨?_, ?_, ?_⟩
  · cases x₁ <;> cases x₂ <;> cases x₃ <;> rfl
  · cases x₁ <;> cases x₂ <;> cases x₃ <;> rfl
  · cases x₁ <;> cases x₂ <;> cases x₃ <;> rfl

theorem groupZ_thm2_f004_closed_form_pair_disagreement_from_hamming_weight :
    let dis_of_weight := fun (m k : ℕ) => k * (m - k)
    dis_of_weight 3 0 = 0 ∧
    dis_of_weight 3 1 = 2 ∧
    dis_of_weight 3 2 = 2 ∧
    dis_of_weight 3 3 = 0 := by
  decide

theorem groupZ_thm3_f004_pooled_pair_disagreement_weight_distribution_sum
    (N₀ N₁ N₂ N₃ : ℕ) :
    N₀ * (0 * 3) + N₁ * (1 * 2) + N₂ * (2 * 1) + N₃ * (3 * 0) = 2 * (N₁ + N₂) := by
  ring

theorem groupZ_thm4_f005_spin_slot_sum_square_mod_eight_nae_invariant
    (b₁ b₂ b₃ : Bool) :
    let s₁ : ℤ := if b₁ then 1 else -1
    let s₂ : ℤ := if b₂ then 1 else -1
    let s₃ : ℤ := if b₃ then 1 else -1
    let viol : ℤ := if cNAEZ b₁ b₂ b₃ then 0 else 1
    (s₁ + s₂ + s₃) ^ 2 = 1 + 8 * viol ∧
    ((s₁ + s₂ + s₃) ^ 2 = 1 ↔ cNAEZ b₁ b₂ b₃ = true) := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> decide

theorem groupZ_thm5_f007_first_isomorphism_factor_theorem_for_observables
    {Inst Obs : Type*} [DecidableEq Obs]
    (ans : Inst → Bool) (φ : Inst → Obs) :
    (∃ g : Obs → Bool, ∀ x : Inst, g (φ x) = ans x) ↔
    (∀ x y : Inst, φ x = φ y → ans x = ans y) := by
  constructor
  · rintro ⟨g, hg⟩ x y h_eq
    rw [← hg x, ← hg y, h_eq]
  · intro h_noncolliding
    classical
    refine ⟨fun o => if h : ∃ x : Inst, φ x = o then ans (Classical.choose h) else false, ?_⟩
    intro x
    have h_ex : ∃ x' : Inst, φ x' = φ x := ⟨x, rfl⟩
    simp only [dif_pos h_ex]
    exact h_noncolliding (Classical.choose h_ex) x (Classical.choose_spec h_ex)

theorem groupZ_thm6_r61_2f_s40_two_of_four_quadratic_moment_characterization
    (b₁ b₂ b₃ b₄ : Bool) :
    let x₁ : ℤ := if b₁ then 1 else 0
    let x₂ : ℤ := if b₂ then 1 else 0
    let x₃ : ℤ := if b₃ then 1 else 0
    let x₄ : ℤ := if b₄ then 1 else 0
    ((x₁ + x₂ + x₃ + x₄ - 2) ^ 2 = 0) ↔ (x₁ + x₂ + x₃ + x₄ = 2) := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> decide

theorem groupZ_thm7_s08_feedback_vertex_set_reduces_block_branching_exponent
    (f s D_nq : ℕ) (h_fvs : f ≤ s) :
    (2 ^ f) * D_nq ≤ (2 ^ s) * D_nq :=
  Nat.mul_le_mul_right D_nq (Nat.pow_le_pow_right (by omega) h_fvs)
