-- ASI 'Answer Group F' Lean block, code verbatim (doc-comments dropped). Sonnet compile 2026-12-01:
-- thm1: ERROR (linarith fails: hypothesis -9/64 gives 55/512 < 7/64)   thm10: PARSE ERROR (`λ` is reserved)
-- thm2,3,4,5,6,7,8,9,11,12: compile.  See ledger/part-k/PART_K_AUDIT.md
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

noncomputable section
open Real

theorem groupF_thm1_codex_I3_local_sign_atom_mass_lower_bound
    (abs_y1 abs_y2 abs_y3 err_segre : ℝ)
    (hy1 : 0 ≤ abs_y1) (hy2 : 0 ≤ abs_y2) (hy3 : 0 ≤ abs_y3)
    (h_err_bound : -(9 / 64 : ℝ) ≤ err_segre) :
    let prod_part := (1 + abs_y1) * (1 + abs_y2) * (1 + abs_y3)
    let p_m_at_sign := (prod_part + err_segre) / 8
    1 ≤ prod_part ∧ (7 / 64 : ℝ) ≤ p_m_at_sign ∧ 0 < p_m_at_sign := by
  intro prod_part p_m_at_sign
  have h12 : 1 ≤ (1 + abs_y1) * (1 + abs_y2) := by nlinarith
  have h123 : 1 ≤ prod_part := by
    dsimp [prod_part]
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ ((1 + abs_y1) * (1 + abs_y2)) * (1 + abs_y3) :=
          mul_le_mul h12 (by linarith) zero_le_one (by linarith)
  have h_pm : (7 / 64 : ℝ) ≤ p_m_at_sign := by
    dsimp [p_m_at_sign]; linarith
  exact ⟨h123, h_pm, by linarith⟩

theorem groupF_thm2_d8_codex_I3_optimal_face_atom_stripping_exact_cooptimality
    (E_Ystar E_delta_s E_Yrem α_min : ℝ)
    (hα_pos : 0 < α_min) (hα_lt1 : α_min < 1)
    (h_linear_decomp : E_Ystar = α_min * E_delta_s + (1 - α_min) * E_Yrem)
    (h_opt_vs_s : E_Ystar ≤ E_delta_s)
    (h_opt_vs_rem : E_Ystar ≤ E_Yrem) :
    E_delta_s = E_Ystar ∧ E_Yrem = E_Ystar := by
  have h_1_sub_pos : 0 < 1 - α_min := by linarith
  have h_rem_nonneg : 0 ≤ (1 - α_min) * (E_Yrem - E_Ystar) :=
    mul_nonneg (le_of_lt h_1_sub_pos) (by linarith)
  have h_s_nonneg : 0 ≤ α_min * (E_delta_s - E_Ystar) :=
    mul_nonneg (le_of_lt hα_pos) (by linarith)
  have h_sum_zero :
      α_min * (E_delta_s - E_Ystar) + (1 - α_min) * (E_Yrem - E_Ystar) = 0 := by
    linarith
  have h_s_zero : α_min * (E_delta_s - E_Ystar) = 0 := by linarith
  have h_r_zero : (1 - α_min) * (E_Yrem - E_Ystar) = 0 := by linarith
  have hs_eq : E_delta_s - E_Ystar = 0 :=
    (mul_eq_zero.mp h_s_zero).resolve_left (ne_of_gt hα_pos)
  have hr_eq : E_Yrem - E_Ystar = 0 :=
    (mul_eq_zero.mp h_r_zero).resolve_left (ne_of_gt h_1_sub_pos)
  exact ⟨by linarith, by linarith⟩

theorem groupF_thm3_sonnet_qj1_qj3_prefix_extension_telescopes_to_kappa_one_unit_margin
    (r : ℕ) (a_P : ℕ → ℝ) (a_B : ℕ → ℝ) (E_XOR : ℝ)
    (h_init : a_P 0 = 0)
    (h_contradiction : a_P r = 2)
    (h_step_subadd : ∀ k ∈ Finset.range r, a_P (k + 1) - a_P k ≤ a_B k)
    (h_energy_def : ∑ k ∈ Finset.range r, a_B k = 2 * E_XOR) :
    2 ≤ ∑ k ∈ Finset.range r, a_B k ∧ 1 ≤ E_XOR := by
  have h_tele : ∑ k ∈ Finset.range r, (a_P (k + 1) - a_P k) = a_P r - a_P 0 :=
    Finset.sum_range_sub a_P r
  rw [h_contradiction, h_init, sub_zero] at h_tele
  have h_le : ∑ k ∈ Finset.range r, (a_P (k + 1) - a_P k) ≤ ∑ k ∈ Finset.range r, a_B k :=
    Finset.sum_le_sum h_step_subadd
  rw [h_tele] at h_le
  exact ⟨h_le, by linarith⟩

theorem groupF_thm4_sonnet_stuck_point_local_uniform_affine_block_distribution
    (g_B : ℝ) (hg_sq : g_B ^ 2 = 1) :
    let mass_sum := (1 / 4 : ℝ) + 1 / 4 + 1 / 4 + 1 / 4
    let Y_single := (1 - 1 + 1 - 1 : ℝ) / 4
    let Y_pair := (1 - 1 - 1 + 1 : ℝ) / 4
    let Y_triple := 4 * (g_B / 4)
    let block_defect := 1 - g_B * Y_triple
    mass_sum = 1 ∧ Y_single = 0 ∧ Y_pair = 0 ∧ Y_triple = g_B ∧ block_defect = 0 := by
  intro mass_sum Y_single Y_pair Y_triple block_defect
  have h_tr : Y_triple = g_B := by dsimp [Y_triple]; ring
  have h_def : block_defect = 0 := by
    dsimp [block_defect]; rw [h_tr, ← sq, hg_sq, sub_self]
  refine ⟨by dsimp [mass_sum]; norm_num,
          by dsimp [Y_single]; norm_num,
          by dsimp [Y_pair]; norm_num,
          h_tr, h_def⟩

theorem groupF_thm5_codex_I2_sharp_four_thirds_distance_lp_lower_bound
    (A q : ℝ) (hA_le1 : A ≤ 1) (h_overlap_force : A ≤ 3 * q) :
    let D_LP := q + A + 2 * (1 - A)
    (4 / 3 : ℝ) ≤ D_LP ∧
    ((A = 1 ∧ q = 1 / 3) → D_LP = 4 / 3) := by
  intro D_LP
  have h_q : A / 3 ≤ q := by linarith
  have h_ge : (4 / 3 : ℝ) ≤ D_LP := by
    dsimp [D_LP]
    calc (4 / 3 : ℝ) = 2 - (2 / 3 : ℝ) * 1 := by norm_num
      _ ≤ 2 - (2 / 3 : ℝ) * A := by linarith
      _ = (A / 3) + A + 2 * (1 - A) := by ring
      _ ≤ q + A + 2 * (1 - A) := by linarith
  refine ⟨h_ge, ?_⟩
  rintro ⟨rfl, rfl⟩
  dsimp [D_LP]; norm_num

theorem groupF_thm6_j009_distance_lp_forced_outside_flip_strictly_reduces_distance
    (dist_before dist_after : ℕ)
    (h_before : dist_before = 2)
    (h_forced_w_flip : dist_after = dist_before - 1) :
    dist_after = 1 ∧ dist_after < dist_before := by
  omega

theorem groupF_thm7_codex_I1_minority_mass_group_count_and_flip_radius_bound
    (G_completed : ℕ) (s_total : ℝ)
    (h_each_completed_gt_half : (G_completed : ℝ) * (1 / 2 : ℝ) ≤ s_total) :
    (G_completed : ℝ) ≤ 2 * s_total ∧
    3 * (G_completed + 1) = 3 * G_completed + 3 := by
  exact ⟨by linarith, by ring⟩

theorem groupF_thm8_j001_signed_binary_exclusion_count_quadratic_bound
    (N : ℕ) :
    2 * N * (N - 1) ≤ 2 * (N ^ 2) := by
  have : N * (N - 1) ≤ N * N := Nat.mul_le_mul_left N (Nat.sub_le N 1)
  linarith [sq N]

theorem groupF_thm9_j003_pure_triple_parity_plus_or_clause_forces_nonzero_singleton_and_pair_sums
    (p₁ p₂ p₃ : ℝ) (h_prob_sum : p₁ + p₂ + p₃ = 1) :
    let Y₁ := p₁ * 1 + p₂ * 1 + p₃ * (-1)
    let Y₂ := p₁ * 1 + p₂ * (-1) + p₃ * 1
    let Y₃ := p₁ * (-1) + p₂ * 1 + p₃ * 1
    let Y₁₂ := p₁ * (1 * 1) + p₂ * (1 * (-1)) + p₃ * ((-1) * 1)
    let Y₂₃ := p₁ * (1 * (-1)) + p₂ * ((-1) * 1) + p₃ * (1 * 1)
    let Y₁₃ := p₁ * (1 * (-1)) + p₂ * (1 * 1) + p₃ * ((-1) * 1)
    Y₁ + Y₂ + Y₃ = 1 ∧ Y₁₂ + Y₂₃ + Y₁₃ = -1 := by
  intro Y₁ Y₂ Y₃ Y₁₂ Y₂₃ Y₁₃
  constructor
  · dsimp [Y₁, Y₂, Y₃]; linarith
  · dsimp [Y₁₂, Y₂₃, Y₁₃]; linarith

theorem groupF_thm10_j004_dual_multiplier_weighted_global_slack_bound
    (λ_cut slack_cut total_dual_penalty : ℝ)
    (hλ_pos : 1 ≤ λ_cut) (h_slack_nonneg : 0 ≤ slack_cut)
    (h_penalty_bound : λ_cut * slack_cut ≤ total_dual_penalty)
    (h_small_penalty : total_dual_penalty < 1) :
    slack_cut < 1 := by
  have h1 : 1 * slack_cut ≤ λ_cut * slack_cut :=
    mul_le_mul_of_nonneg_right hλ_pos h_slack_nonneg
  linarith

theorem groupF_thm11_sonnet_qj4_treewidth_w_caps_intermediate_parity_support_at_w_plus_one
    (w support_size_at_bag cap_d : ℕ)
    (h_bag_size : support_size_at_bag ≤ w + 1)
    (h_cap_chosen : w + 1 ≤ cap_d) :
    support_size_at_bag ≤ cap_d :=
  le_trans h_bag_size h_cap_chosen

theorem groupF_thm12_grand_groupF_master_synthesis_capstone
    (E_Ystar E_delta_s E_Yrem α_min : ℝ)
    (hα0 : 0 < α_min) (hα1 : α_min < 1)
    (h_lin : E_Ystar = α_min * E_delta_s + (1 - α_min) * E_Yrem)
    (h_os : E_Ystar ≤ E_delta_s) (h_or : E_Ystar ≤ E_Yrem)
    (r : ℕ) (a_P a_B : ℕ → ℝ) (E_XOR : ℝ)
    (hp0 : a_P 0 = 0) (hpr : a_P r = 2)
    (h_sub : ∀ k ∈ Finset.range r, a_P (k + 1) - a_P k ≤ a_B k)
    (h_exor : ∑ k ∈ Finset.range r, a_B k = 2 * E_XOR)
    (A q : ℝ) (hA1 : A ≤ 1) (hAq : A ≤ 3 * q)
    (p₁ p₂ p₃ : ℝ) (hp_sum : p₁ + p₂ + p₃ = 1) :
    (E_delta_s = E_Ystar) ∧
    (1 ≤ E_XOR) ∧
    ((4 / 3 : ℝ) ≤ q + A + 2 * (1 - A)) ∧
    ((p₁ + p₂ - p₃) + (p₁ - p₂ + p₃) + (-p₁ + p₂ + p₃) = 1) := by
  have h2 := (groupF_thm2_d8_codex_I3_optimal_face_atom_stripping_exact_cooptimality
    E_Ystar E_delta_s E_Yrem α_min hα0 hα1 h_lin h_os h_or).1
  have h3 := (groupF_thm3_sonnet_qj1_qj3_prefix_extension_telescopes_to_kappa_one_unit_margin
    r a_P a_B E_XOR hp0 hpr h_sub h_exor).2
  have h5 := (groupF_thm5_codex_I2_sharp_four_thirds_distance_lp_lower_bound
    A q hA1 hAq).1
  have h9 : (p₁ + p₂ - p₃) + (p₁ - p₂ + p₃) + (-p₁ + p₂ + p₃) = 1 := by linarith
  exact ⟨h2, h3, h5, h9⟩
