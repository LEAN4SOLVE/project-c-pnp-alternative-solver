-- ASI 'Sheet 013' Lean block, code verbatim (doc-comments dropped). The transmission is CUT OFF inside layer52_thm6;
-- thm6..thm12 were never delivered.  Sonnet compile 2026-12-01: thm1-thm5 compile with 0 errors.
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

noncomputable section
open Real

theorem layer52_thm1_atom_stripping_on_zero_energy_face_has_zero_m_accumulation
    (M : ℕ) (α_min : ℝ) (E_m_delta_s E_m_rem : Fin M → ℝ)
    (hα_pos : 0 < α_min) (hα_lt1 : α_min < 1)
    (h_s_nonneg : ∀ m : Fin M, 0 ≤ E_m_delta_s m)
    (h_rem_nonneg : ∀ m : Fin M, 0 ≤ E_m_rem m)
    (h_lp_zero :
      ∑ m : Fin M, (α_min * E_m_delta_s m + (1 - α_min) * E_m_rem m) = 0) :
    (∀ m : Fin M, E_m_delta_s m = 0) ∧ (∑ m : Fin M, E_m_delta_s m = 0) := by
  have h1_sub_pos : 0 < 1 - α_min := by linarith
  have h_term_nonneg : ∀ m ∈ (Finset.univ : Finset (Fin M)),
      0 ≤ α_min * E_m_delta_s m + (1 - α_min) * E_m_rem m := by
    intro m _
    exact add_nonneg (mul_nonneg (le_of_lt hα_pos) (h_s_nonneg m))
                     (mul_nonneg (le_of_lt h1_sub_pos) (h_rem_nonneg m))
  have h_all_terms_zero : ∀ m ∈ (Finset.univ : Finset (Fin M)),
      α_min * E_m_delta_s m + (1 - α_min) * E_m_rem m = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg h_term_nonneg).mp h_lp_zero
  have h_each_s_zero : ∀ m : Fin M, E_m_delta_s m = 0 := by
    intro m
    have hm := h_all_terms_zero m (Finset.mem_univ m)
    have h_a_nonneg : 0 ≤ α_min * E_m_delta_s m :=
      mul_nonneg (le_of_lt hα_pos) (h_s_nonneg m)
    have h_b_nonneg : 0 ≤ (1 - α_min) * E_m_rem m :=
      mul_nonneg (le_of_lt h1_sub_pos) (h_rem_nonneg m)
    have h_a_zero : α_min * E_m_delta_s m = 0 := by linarith
    exact (mul_eq_zero.mp h_a_zero).resolve_left (ne_of_gt hα_pos)
  refine ⟨h_each_s_zero, ?_⟩
  exact Finset.sum_eq_zero (fun m _ => h_each_s_zero m)

theorem layer52_thm2_stripped_local_table_is_valid_probability_distribution
    (p_star : Fin 8 → ℝ) (idx_s : Fin 8) (α_min : ℝ)
    (hα_lt1 : α_min < 1)
    (h_nonneg : ∀ σ : Fin 8, 0 ≤ p_star σ)
    (h_sum_one : ∑ σ : Fin 8, p_star σ = 1)
    (h_atom_ge : α_min ≤ p_star idx_s) :
    let p_rem : Fin 8 → ℝ := fun σ =>
      (p_star σ - (if σ = idx_s then α_min else 0)) / (1 - α_min)
    (∀ σ : Fin 8, 0 ≤ p_rem σ) ∧ (∑ σ : Fin 8, p_rem σ = 1) := by
  intro p_rem
  have h_denom_pos : 0 < 1 - α_min := by linarith
  have h_denom_ne : 1 - α_min ≠ 0 := ne_of_gt h_denom_pos
  refine ⟨?_, ?_⟩
  · intro σ
    dsimp [p_rem]
    apply div_nonneg _ (le_of_lt h_denom_pos)
    split_ifs with h_eq
    · subst h_eq; linarith
    · linarith [h_nonneg σ]
  · dsimp [p_rem]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, h_sum_one]
    have h_ite_sum : (∑ x : Fin 8, if x = idx_s then α_min else 0) = α_min := by
      rw [Finset.sum_ite_eq' Finset.univ idx_s (fun _ => α_min)]
      simp
    rw [h_ite_sum]
    exact div_self h_denom_ne

theorem layer52_thm3_j001_j003_triple_parity_plus_3or_collapses_to_three_binary_2sat_clauses
    (u₁ u₂ u₃ : ℝ)
    (hu1 : u₁ = 1 ∨ u₁ = -1) (hu2 : u₂ = 1 ∨ u₂ = -1) (hu3 : u₃ = 1 ∨ u₃ = -1)
    (h_pure_triple_parity : u₁ * u₂ * u₃ = -1)
    (h_3or_clause_satisfied : ¬(u₁ = -1 ∧ u₂ = -1 ∧ u₃ = -1)) :
    ((1 - u₁) * (1 - u₂) = 0) ∧
    ((1 - u₂) * (1 - u₃) = 0) ∧
    ((1 - u₁) * (1 - u₃) = 0) ∧
    (u₁ + u₂ + u₃ = 1) := by
  rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl <;> rcases hu3 with rfl | rfl
  · norm_num at h_pure_triple_parity
  · refine ⟨by ring, by ring, by ring, by ring⟩
  · refine ⟨by ring, by ring, by ring, by ring⟩
  · norm_num at h_pure_triple_parity
  · refine ⟨by ring, by ring, by ring, by ring⟩
  · norm_num at h_pure_triple_parity
  · norm_num at h_pure_triple_parity
  · exact False.elim (h_3or_clause_satisfied ⟨rfl, rfl, rfl⟩)

theorem layer52_thm4_j003_opposite_triple_parity_makes_3or_clause_redundant
    (u₁ u₂ u₃ : ℝ)
    (hu1 : u₁ = 1 ∨ u₁ = -1) (hu2 : u₂ = 1 ∨ u₂ = -1) (hu3 : u₃ = 1 ∨ u₃ = -1)
    (h_even_triple_parity : u₁ * u₂ * u₃ = 1) :
    (1 - u₁) * (1 - u₂) * (1 - u₃) = 0 := by
  rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl <;> rcases hu3 with rfl | rfl
  · ring
  · norm_num at h_even_triple_parity
  · norm_num at h_even_triple_parity
  · ring
  · norm_num at h_even_triple_parity
  · ring
  · ring
  · norm_num at h_even_triple_parity

theorem layer52_thm5_j009_distance_lp_bounds_sign_disagreement_cardinality
    (k_disagree : ℕ) (D_LP_v rest_mass : ℝ)
    (h_rest_nonneg : 0 ≤ rest_mass)
    (h_markov_decomp : (k_disagree : ℝ) * (1 / 2 : ℝ) + rest_mass ≤ D_LP_v) :
    (k_disagree : ℝ) ≤ 2 * D_LP_v := by
  linarith
