import ProjectC

/-!
Concrete carriers promoted from Desktop museum Group AB.  These are local
algebra/handshake facts; they do not assert a circuit lower bound or solve the
terminal P-versus-NP question.
-/

theorem museum_semiring_idempotence_vs_counting_cancellativity :
    (∀ b : Bool, b || b = b) ∧
    (∀ a : ℕ, a + a = a ↔ a = 0) := by
  refine ⟨?_, ?_⟩
  · intro b; cases b <;> rfl
  · intro a; omega

theorem museum_four_regular_matching_deficiency
    {V : Type*} [Fintype V] (deg : V → ℕ) (k : ℕ)
    (h_four : ∀ v : V, deg v = 4)
    (h_handshake : ∑ v : V, deg v = 3 * k) :
    Fintype.card V ≤ k ∧ 3 * (k - Fintype.card V) = Fintype.card V := by
  have h_sum : ∑ v : V, deg v = 4 * Fintype.card V := by
    trans ∑ _v : V, 4
    · exact Finset.sum_congr rfl (fun v _ => h_four v)
    · rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rw [h_sum] at h_handshake
  constructor <;> omega

/-- Exact local seam: duplicate existential witnesses collapse in Bool, but
counting multiplicity remains visible in Nat. -/
theorem museum_boolean_exists_collapses_duplicates
    (b : Bool) : b || b = b := by cases b <;> rfl

theorem museum_nat_duplicate_count_is_nonzero
    (a : ℕ) (ha : 0 < a) : a + a > a := by omega
