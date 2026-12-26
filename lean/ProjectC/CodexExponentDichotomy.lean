import ProjectC
import Mathlib.Tactic

noncomputable section

/-! Explicit n,m exponent dichotomy for the user's alternative polynomial target.

This does not choose a side of P versus NP.  It makes the exact remaining
question checkable: either one finite exponent bounds the exponent function on
all input sizes, or the exponent function exceeds every proposed constant. -/

theorem exponent_function_bounded_or_unbounded
    (c : ℕ → ℕ → ℕ) :
    (∃ C : ℕ, ∀ n m : ℕ, c n m ≤ C) ∨
      (∀ C : ℕ, ∃ n m : ℕ, C < c n m) := by
  by_cases h : ∃ C : ℕ, ∀ n m : ℕ, c n m ≤ C
  · exact Or.inl h
  · right
    push_neg at h
    exact h

theorem bounded_exponent_gives_uniform_power_bound
    (c : ℕ → ℕ → ℕ) (C : ℕ)
    (hC : ∀ n m : ℕ, c n m ≤ C) :
    ∀ n m : ℕ, 0 < n → n ^ c n m ≤ n ^ C := by
  intro n m hn
  exact Nat.pow_le_pow_right hn (hC n m)

theorem bounded_exponent_gives_two_resource_bound
    (c : ℕ → ℕ → ℕ) (C : ℕ)
    (hC : ∀ n m : ℕ, c n m ≤ C) :
    ∀ n m : ℕ, 0 < n → 0 < m →
      n ^ c n m + m ^ c n m ≤ n ^ C + m ^ C := by
  intro n m hn hm
  exact Nat.add_le_add
    (bounded_exponent_gives_uniform_power_bound c C hC n m hn)
    (Nat.pow_le_pow_right hm (hC n m))
