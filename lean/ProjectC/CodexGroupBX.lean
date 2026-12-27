import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

noncomputable section

namespace ProjectC

/-! Exact separation of finite-horizon practicality from asymptotic complexity.
The first theorem is the finiteness trap; the later theorems state the useful
bounded-structure regime and the precise asymptotic divergence condition. -/

theorem groupBX_thm1_finite_horizon_constant_trap
    (N_max : ℕ) (T : ℕ → ℕ) :
    ∃ C₀ : ℕ, ∀ n : ℕ, n ≤ N_max → T n ≤ C₀ := by
  refine ⟨(Finset.range (N_max + 1)).sup T, fun n hn => ?_⟩
  exact Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

theorem groupBX_thm2_practical_horizon_exponential_envelope :
    (2 ^ (800 / 100) : ℕ) = 256 ∧ 256 < 800 ^ 2 ∧
    (2 ^ (1000 / 100) : ℕ) = 1024 ∧ 1024 < 1000 ^ 2 := by
  decide

theorem groupBX_thm3_constructible_bounded_width_is_linear_given_bound
    (w₀ : ℕ) (T_contraction : ℕ → ℕ)
    (h_linear_at_w0 : ∀ n : ℕ, T_contraction n ≤ (2 ^ w₀) * n) :
    ∃ C : ℕ, ∀ n : ℕ, T_contraction n ≤ C * n :=
  ⟨2 ^ w₀, h_linear_at_w0⟩

theorem groupBX_thm4_superpolynomial_growth_excludes_one_uniform_polynomial_bound
    (T : ℕ → ℕ)
    (h_super : ∀ c : ℕ, ∃ n : ℕ, n ^ c < T n) :
    ¬ ∃ c : ℕ, ∀ n : ℕ, T n ≤ n ^ c := by
  rintro ⟨c, hpoly⟩
  obtain ⟨n, hn⟩ := h_super c
  exact (Nat.not_lt_of_ge (hpoly n)) hn

theorem groupBX_thm5_finite_horizon_does_not_imply_global_polynomial
    (N_max : ℕ) (T : ℕ → ℕ) (C : ℕ)
    (h_bad : C < T (N_max + 1)) :
    ¬ (∀ n : ℕ, T n ≤ C) := by
  intro h
  exact (Nat.not_lt_of_ge (h (N_max + 1))) h_bad

theorem groupBX_thm6_practical_and_asymptotic_statements_are_distinct
    (N_max C : ℕ) (T : ℕ → ℕ)
    (h_horizon : ∀ n ≤ N_max, T n ≤ C)
    (h_super : ∀ c : ℕ, ∃ n : ℕ, n ^ c < T n) :
    (∃ C₀, ∀ n ≤ N_max, T n ≤ C₀) ∧
    ¬ ∃ c : ℕ, ∀ n, T n ≤ n ^ c := by
  refine ⟨⟨C, h_horizon⟩, ?_⟩
  exact groupBX_thm4_superpolynomial_growth_excludes_one_uniform_polynomial_bound T h_super

end ProjectC
