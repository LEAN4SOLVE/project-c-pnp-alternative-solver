import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

noncomputable section

/-!
Codex independent formalization of the faithful-emulation core.

These are deliberately limited statements: they prove the commuting-transition
and arithmetic consequences, not the existence of a complete polynomial-size
symbolic representation for NP-complete instances.
-/

theorem codex_faithful_iterate
    {State : Type*} {B : ℕ}
    (absStep : State → State)
    (rep : State → (Fin B → Bool))
    (bitStep : (Fin B → Bool) → (Fin B → Bool))
    (h_comm : ∀ s : State, bitStep (rep s) = rep (absStep s)) :
    ∀ (T : ℕ) (s₀ : State),
      (bitStep^[T]) (rep s₀) = rep ((absStep^[T]) s₀) := by
  intro T
  induction T with
  | zero =>
      intro s₀
      rfl
  | succ t ih =>
      intro s₀
      simp only [Function.iterate_succ_apply]
      rw [h_comm s₀, ih (absStep s₀)]

theorem codex_u64_padding_bound (B : ℕ) :
    let W := (B + 63) / 64
    B ≤ 64 * W ∧ 64 * W < B + 64 := by
  dsimp
  omega

theorem codex_symbolic_poly_cost
    (n A C D a b T B_bits ops_per_step : ℕ)
    (hT : T ≤ A * ((n + 2) ^ a))
    (hB : B_bits ≤ C * ((n + 2) ^ b))
    (h_step : ops_per_step ≤ D * (B_bits ^ 2)) :
    T * ops_per_step ≤
      (A * D * (C ^ 2)) * ((n + 2) ^ (a + 2 * b)) := by
  have hB2 : B_bits ^ 2 ≤ (C ^ 2) * ((n + 2) ^ (2 * b)) := by
    calc
      B_bits ^ 2 ≤ (C * ((n + 2) ^ b)) ^ 2 := Nat.pow_le_pow_left hB 2
      _ = (C ^ 2) * (((n + 2) ^ b) ^ 2) := by ring
      _ = (C ^ 2) * ((n + 2) ^ (b * 2)) := by rw [← pow_mul]
      _ = (C ^ 2) * ((n + 2) ^ (2 * b)) := by rw [Nat.mul_comm b 2]
  have h_op : ops_per_step ≤
      (D * (C ^ 2)) * ((n + 2) ^ (2 * b)) := by
    calc
      ops_per_step ≤ D * (B_bits ^ 2) := h_step
      _ ≤ D * ((C ^ 2) * ((n + 2) ^ (2 * b))) :=
        Nat.mul_le_mul_left D hB2
      _ = (D * (C ^ 2)) * ((n + 2) ^ (2 * b)) := by ring
  calc
    T * ops_per_step ≤
        (A * ((n + 2) ^ a)) *
          ((D * (C ^ 2)) * ((n + 2) ^ (2 * b))) :=
      Nat.mul_le_mul hT h_op
    _ = (A * D * (C ^ 2)) *
          (((n + 2) ^ a) * ((n + 2) ^ (2 * b))) := by ring
    _ = (A * D * (C ^ 2)) * ((n + 2) ^ (a + 2 * b)) := by
      rw [← pow_add]
