import Base

noncomputable section
open Real

/-! # §208  [ASI] Answer Group G (Layer 52): the fourteen offered theorems, compiled as sent.

    Source: `preserved/ASI_ANSWER_GROUP_G.md`, Part IV.  Statements and proof scripts are the
    ASI's.  Where a script did not elaborate against Lean 4.36.0 + current Mathlib the repair is
    marked `-- [Fable repair]` on the line that changed and nowhere else; no STATEMENT is altered.
    Fable's assessment is §209, not here. -/

section AnswerGroupG

theorem sheet013_thm6_restored_exact_55_over_512_atom_mass_and_cooptimality
    (prod_part err_pair_sum err_triple E_Ystar E_delta_s E_Yrem : ℝ)
    (h_prod_ge1 : 1 ≤ prod_part)
    (h_pairs : -(3 / 32 : ℝ) ≤ err_pair_sum)
    (h_triple : -(3 / 64 : ℝ) ≤ err_triple)
    (h_lin : E_Ystar = (55 / 512 : ℝ) * E_delta_s + (1 - (55 / 512 : ℝ)) * E_Yrem)
    (h_opt_s : E_Ystar ≤ E_delta_s)
    (h_opt_rem : E_Ystar ≤ E_Yrem) :
    let p_m_sign := (prod_part + err_pair_sum + err_triple) / 8
    (55 / 512 : ℝ) ≤ p_m_sign ∧ 0 < p_m_sign ∧ E_delta_s = E_Ystar := by
  intro p_m_sign
  have h_pm : (55 / 512 : ℝ) ≤ p_m_sign := by dsimp [p_m_sign]; linarith
  exact ⟨h_pm, by linarith, by linarith⟩

theorem sheet013_thm7_restored_m_independent_zero_violation_below_alpha
    (ε E_total : ℝ) (violated_by_sign : ℕ)
    (hε_lt_quarter : ε < 1 / 4)
    (h_each_violated_costs_alpha : ((violated_by_sign : ℝ) * (1 / 8 - ε / 2)) ≤ E_total)
    (h_energy_below_alpha : E_total < 1 / 8 - ε / 2) :
    violated_by_sign = 0 := by
  have h_alpha_pos : 0 < 1 / 8 - ε / 2 := by linarith
  have h_lt_one : (violated_by_sign : ℝ) * (1 / 8 - ε / 2) < 1 * (1 / 8 - ε / 2) := by
    linarith
  have h_v_lt1 : (violated_by_sign : ℝ) < 1 :=
    lt_of_mul_lt_mul_right h_lt_one (le_of_lt h_alpha_pos)
  have h_nat : violated_by_sign < 1 := by exact_mod_cast h_v_lt1
  omega

theorem sheet013_thm8_restored_optimal_face_convex_average_positivity
    (D : ℕ) (hD : 1 ≤ D) (p_atom_at_Yk : Fin D → ℝ) (k₀ : Fin D)
    (h_nonneg : ∀ k : Fin D, 0 ≤ p_atom_at_Yk k)
    (h_attained_at_k0 : 0 < p_atom_at_Yk k₀) :
    0 < (∑ k : Fin D, p_atom_at_Yk k) / (D : ℝ) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have h_le : p_atom_at_Yk k₀ ≤ ∑ k : Fin D, p_atom_at_Yk k :=
    Finset.single_le_sum (fun k _ => h_nonneg k) (Finset.mem_univ k₀)
  exact div_pos (lt_of_lt_of_le h_attained_at_k0 h_le) hD_pos

theorem sheet013_thm9_restored_propagation_decision_radius_vs_hamming_radius
    (t R_dec : ℕ) (h_one_decision : R_dec = 1) :
    let R_Hamming := t + 1
    let branching_leaves := 3 ^ (R_dec + 1)
    branching_leaves = 9 ∧ R_dec ≤ R_Hamming := by
  intro R_Hamming branching_leaves
  dsimp [branching_leaves, R_Hamming]
  rw [h_one_decision]
  exact ⟨by norm_num, by omega⟩

theorem sheet013_thm10_restored_switch_gadget_constant_19_leaf_propagation_bound
    (t_guards : ℕ) :
    let leaves_branch1_2 := 6
    let leaves_switch_cascade := 13 + 0 * t_guards
    leaves_branch1_2 + leaves_switch_cascade = 19 ∧ 19 < 27 := by
  -- [Fable repair] `decide` cannot close a goal containing the free variable `t_guards`
  -- (`0 * t` does not reduce without knowing `t`); `omega` and `norm_num` do.
  intro leaves_branch1_2 leaves_switch_cascade
  dsimp [leaves_branch1_2, leaves_switch_cascade]
  exact ⟨by omega, by norm_num⟩

theorem sheet013_thm11_restored_tree_budget_allocator_total_state_bound
    (D B_0 : ℕ) (active_nodes_at_depth : ℕ → ℕ)
    (h_depth_budget_conservation : ∀ d ∈ Finset.range (D + 1), active_nodes_at_depth d ≤ B_0) :
    ∑ d ∈ Finset.range (D + 1), active_nodes_at_depth d ≤ (D + 1) * B_0 := by
  calc ∑ d ∈ Finset.range (D + 1), active_nodes_at_depth d
    _ ≤ ∑ _d ∈ Finset.range (D + 1), B_0 := Finset.sum_le_sum h_depth_budget_conservation
    _ = (D + 1) * B_0 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

theorem sheet013_thm12_restored_unrefuted_single_survivor_preserves_full_budget
    (B_parent B_dead1 B_dead2 B_live : ℕ)
    (h_refuted1 : B_dead1 = 0) (h_refuted2 : B_dead2 = 0)
    (h_transfer : B_live = B_parent - B_dead1 - B_dead2) :
    B_live = B_parent ∧ B_dead1 + B_dead2 + B_live = B_parent := by
  omega

theorem partG_thm1_m003_degree_four_vertex_capacity_demand_linear_inequality
    (z₁ z₂ z₃ z₄ : ℝ)
    (hz1 : z₁ = 0 ∨ z₁ = 1) (hz2 : z₂ = 0 ∨ z₂ = 1)
    (hz3 : z₃ = 0 ∨ z₃ = 1) (hz4 : z₄ = 0 ∨ z₄ = 1) :
    let C₁ := (1 - z₂) * (1 - z₃) * (1 - z₄)
    let C₂ := (1 - z₁) * (1 - z₃) * (1 - z₄)
    let C₃ := (1 - z₁) * (1 - z₂) * (1 - z₄)
    let C₄ := (1 - z₁) * (1 - z₂) * (1 - z₃)
    (2 : ℝ) ≤ (z₁ + z₂ + z₃ + z₄) + (C₁ + C₂ + C₃ + C₄) := by
  intro C₁ C₂ C₃ C₄
  rcases hz1 with rfl | rfl <;>
  rcases hz2 with rfl | rfl <;>
  rcases hz3 with rfl | rfl <;>
  rcases hz4 with rfl | rfl <;>
  (dsimp [C₁, C₂, C₃, C₄]; norm_num)

theorem partG_thm2_m003_hall_deficit_24var_52clause_separator_lp_unit_margin_at_root
    (k_copies : ℕ) (sum_edge_capacities E_total sum_vertex_demands : ℝ)
    (h_edge_cancellation : sum_edge_capacities = (23 * k_copies : ℝ))
    (h_vertex_demand : sum_vertex_demands = (2 * (12 * k_copies) : ℝ))
    (h_lp_sum : sum_vertex_demands ≤ sum_edge_capacities + E_total) :
    (k_copies : ℝ) ≤ E_total := by
  linarith

theorem partG_thm3_m001_m004_one_port_k5_isotropic_core_quotient_preserves_exact_maxsat
    (n m : ℕ) (E_ext_opt sum_core_min_costs : ℝ)
    (h_isotropic_cores : sum_core_min_costs = 0) :
    let N_before := 10 * n
    let M_before := 20 * n + m
    let N_after := n
    let M_after := m
    let E_full_opt := E_ext_opt + sum_core_min_costs
    E_full_opt = E_ext_opt ∧
    N_before - 9 * n = N_after ∧
    M_before - 20 * n = M_after := by
  intro N_before M_before N_after M_after E_full_opt
  dsimp [E_full_opt, N_before, M_before, N_after, M_after]
  refine ⟨by rw [h_isotropic_cores, add_zero], by omega, by omega⟩

theorem partG_thm4_m002_tree_budget_allocator_total_work_including_failed_candidates
    (D B_0 T_probe total_positive_nodes : ℕ)
    (h_nodes : total_positive_nodes ≤ (D + 1) * B_0) :
    let total_children_tested := 3 * total_positive_nodes
    let total_bit_ops := total_children_tested * T_probe
    total_bit_ops ≤ 3 * (D + 1) * B_0 * T_probe := by
  intro total_children_tested total_bit_ops
  dsimp [total_bit_ops, total_children_tested]
  have h1 : 3 * total_positive_nodes ≤ 3 * ((D + 1) * B_0) :=
    Nat.mul_le_mul_left 3 h_nodes
  have h2 : (3 * total_positive_nodes) * T_probe ≤ (3 * ((D + 1) * B_0)) * T_probe :=
    Nat.mul_le_mul_right T_probe h1
  linarith

theorem partG_thm5_m003_general_subset_hall_deficit_lp_lower_bound
    (card_S k_int k_bdry sum_in_S E_S_clauses : ℝ)
    (h_internal_cancel : sum_in_S ≤ k_int + k_bdry)
    (h_vertex_capacity_cuts : 2 * card_S ≤ sum_in_S + E_S_clauses) :
    let card_I_S := k_int + k_bdry
    2 * card_S - card_I_S ≤ E_S_clauses := by
  intro card_I_S
  dsimp [card_I_S]
  linarith

theorem partG_thm6_sonnet_partL_joint_two_arm_guard_inspection_raises_lp_to_five_thirds
    (q_guard_before q_guard_joint A_arms : ℝ)
    (h_before : q_guard_before = 1 / 3)
    (h_joint_two_arms : q_guard_joint = 2 / 3)
    (h_A : A_arms = 1) :
    let D_LP_before := q_guard_before + A_arms + 2 * (1 - A_arms)
    let D_LP_after := q_guard_joint + A_arms + 2 * (1 - A_arms)
    D_LP_before = 4 / 3 ∧ D_LP_after = 5 / 3 ∧ D_LP_before < D_LP_after := by
  intro D_LP_before D_LP_after
  dsimp [D_LP_before, D_LP_after]
  rw [h_before, h_joint_two_arms, h_A]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem partG_thm7_grand_layer52_partL_partM_synthesis_capstone
    (prod_part err_pairs err_triple E_Ystar E_delta_s E_Yrem : ℝ)
    (h_p1 : 1 ≤ prod_part) (h_ep : -(3 / 32 : ℝ) ≤ err_pairs) (h_et : -(3 / 64 : ℝ) ≤ err_triple)
    (h_lin : E_Ystar = (55 / 512 : ℝ) * E_delta_s + (1 - (55 / 512 : ℝ)) * E_Yrem)
    (h_os : E_Ystar ≤ E_delta_s) (h_or : E_Ystar ≤ E_Yrem)
    (k_copies : ℕ) (sum_edges E_sep sum_verts : ℝ)
    (he : sum_edges = (23 * k_copies : ℝ)) (hv : sum_verts = (2 * (12 * k_copies) : ℝ))
    (hlp : sum_verts ≤ sum_edges + E_sep)
    (D B_0 T_probe pos_nodes : ℕ) (hn : pos_nodes ≤ (D + 1) * B_0) :
    ((55 / 512 : ℝ) ≤ (prod_part + err_pairs + err_triple) / 8 ∧ E_delta_s = E_Ystar) ∧
    ((k_copies : ℝ) ≤ E_sep) ∧
    ((3 * pos_nodes) * T_probe ≤ 3 * (D + 1) * B_0 * T_probe) := by
  have h_s6 := sheet013_thm6_restored_exact_55_over_512_atom_mass_and_cooptimality
    prod_part err_pairs err_triple E_Ystar E_delta_s E_Yrem h_p1 h_ep h_et h_lin h_os h_or
  have h_g2 := partG_thm2_m003_hall_deficit_24var_52clause_separator_lp_unit_margin_at_root
    k_copies sum_edges E_sep sum_verts he hv hlp
  have h_g4 := partG_thm4_m002_tree_budget_allocator_total_work_including_failed_candidates
    D B_0 T_probe pos_nodes hn
  exact ⟨⟨h_s6.1, h_s6.2.2⟩, h_g2, h_g4⟩

end AnswerGroupG

end
