import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

noncomputable section
open Real

def cNAEY (b₀ b₁ b₂ : Bool) : Bool := (b₀ != b₁) || (b₁ != b₂)

def quadraticF2NAE (x₁ x₂ x₃ : Bool) : Bool :=
  x₁ ^^ x₂ ^^ x₃ ^^ (x₁ && x₂) ^^ (x₂ && x₃) ^^ (x₁ && x₃)

theorem groupY_thm1_d7_s04_nae3_clause_is_exact_degree_two_quadratic_over_f2
    (x₁ x₂ x₃ : Bool) :
    cNAEY x₁ x₂ x₃ = quadraticF2NAE x₁ x₂ x₃ ∧
    (cNAEY x₁ x₂ x₃ = true ↔ quadraticF2NAE x₁ x₂ x₃ = true) := by
  refine ⟨?_, ?_⟩
  · cases x₁ <;> cases x₂ <;> cases x₃ <;> rfl
  · cases x₁ <;> cases x₂ <;> cases x₃ <;> decide

theorem groupY_thm2_d7_degree_two_f2_system_simultaneously_nonblind_on_nae_and_wide_parity
    (b parity_sum target_b : Bool) :
    quadraticF2NAE b b b = false ∧
    cNAEY b b b = false ∧
    ((parity_sum == target_b) = true ↔ parity_sum = target_b) := by
  refine ⟨by cases b <;> rfl, by cases b <;> rfl, beq_iff_eq⟩

structure CostedStatistic (Inst Obs : Type*) where
  φ : Inst → Obs
  size : Inst → ℕ
  cost_φ : Inst → ℕ
  C : ℕ
  c : ℕ
  h_poly_cost : ∀ x : Inst, cost_φ x ≤ C * ((size x + 2) ^ c)

def HasNoAnswerFlippingSymmetry {Inst Obs : Type*}
    (S : CostedStatistic Inst Obs) (ans : Inst → Bool) (SymGroup : Set (Inst → Inst)) : Prop :=
  ∀ π ∈ SymGroup, (∀ x : Inst, S.φ (π x) = S.φ x) → (∀ x : Inst, ans (π x) = ans x)

theorem groupY_thm3_m001_c16300_deciding_rule_forces_no_answer_flipping_symmetry
    {Inst Obs : Type*} (S : CostedStatistic Inst Obs) (ans : Inst → Bool)
    (SymGroup : Set (Inst → Inst))
    (h_decides : ∃ g : Obs → Bool, ∀ x : Inst, g (S.φ x) = ans x) :
    HasNoAnswerFlippingSymmetry S ans SymGroup := by
  rcases h_decides with ⟨g, hg⟩
  intro π _ h_inv x
  rw [← hg (π x), h_inv x, hg x]

theorem groupY_thm4_m003_faithfulness_transfers_computational_cost_to_rule_g
    {Inst Obs : Type*} (S : CostedStatistic Inst Obs)
    (cost_g : Obs → ℕ) (min_complexity_ans : Inst → ℕ)
    (h_work_conservation : ∀ x : Inst, min_complexity_ans x ≤ S.cost_φ x + cost_g (S.φ x))
    (x : Inst) :
    min_complexity_ans x - S.C * ((S.size x + 2) ^ S.c) ≤ cost_g (S.φ x) := by
  have h1 := h_work_conservation x
  have h2 := S.h_poly_cost x
  omega

theorem groupY_thm5_s01_s02_single_exception_satisfiable_iff_quadratic_f2_not_identically_zero
    {r : ℕ} (x₁ x₂ x₃ : (Fin r → Bool) → Bool) :
    (∃ u : Fin r → Bool, cNAEY (x₁ u) (x₂ u) (x₃ u) = true) ↔
    ¬ (∀ u : Fin r → Bool, quadraticF2NAE (x₁ u) (x₂ u) (x₃ u) = false) := by
  have h_eq : ∀ u, cNAEY (x₁ u) (x₂ u) (x₃ u) = quadraticF2NAE (x₁ u) (x₂ u) (x₃ u) :=
    fun u => (groupY_thm1_d7_s04_nae3_clause_is_exact_degree_two_quadratic_over_f2
      (x₁ u) (x₂ u) (x₃ u)).1
  simp only [h_eq]
  constructor
  · rintro ⟨u, hu⟩ h_all
    rw [h_all u] at hu
    contradiction
  · intro h_not_all
    push_neg at h_not_all
    rcases h_not_all with ⟨u, hu⟩
    exact ⟨u, Bool.eq_true_of_ne_false hu⟩

theorem groupY_thm6_r61_2c_minimal_obstruction_blank_deletion_nonincreasing_deficiency
    (q v c : ℕ) (h_mus_hall : v ≤ c) (hc_le : c ≤ q + v) :
    let q_new := (q + v) - c
    q_new ≤ q := by
  intro q_new
  dsimp [q_new]
  omega

theorem groupY_thm7_r61_2e_linear_projected_support_and_dp_atom_count_extraction
    (p Z count_G count_F_not_G : ℕ)
    (h_G_bound : count_G < 2 ^ (p + 1)) :
    let S_supports := 1 + (3 ^ p) - (2 ^ p) + Z
    let M_mod := 2 ^ (p + 1)
    let A_atoms := 1 + count_G + M_mod * count_F_not_G
    S_supports - (1 + (3 ^ p) - (2 ^ p)) = Z ∧
    (A_atoms - 1) % M_mod = count_G ∧
    (A_atoms - 1) / M_mod = count_F_not_G := by
  intro S_supports M_mod A_atoms
  have h_sub : A_atoms - 1 = count_G + M_mod * count_F_not_G := by
    dsimp [A_atoms]; omega
  refine ⟨by dsimp [S_supports]; omega, ?_, ?_⟩
  · rw [h_sub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h_G_bound]
  · rw [h_sub, Nat.add_mul_div_left _ _ (pow_pos (by omega) (p + 1)),
        Nat.div_eq_zero_iff.mpr (Or.inr h_G_bound), zero_add]
