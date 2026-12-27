import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

noncomputable section

namespace ProjectC

/-! Goal G3/G4 arithmetic closures.  The universal-search and portfolio results
below are stated with their runtime/share premises explicit: the theorems prove
the optimality arithmetic, not the existence of an undiscovered polynomial
solver. -/

theorem groupBW_thm1_goal4_one_bit_table_is_exact_information_theoretic_space_floor
    (B K : ℕ) (enc : (Fin B → Bool) → (Fin K → Bool))
    (h_lossless : Function.Injective enc) :
    B ≤ K := by
  have h_card := Fintype.card_le_of_injective enc h_lossless
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h_card
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h_card

theorem groupBW_thm2_goal3_dovetail_share_arithmetic
    (L T_star T_univ : ℕ)
    (h_share : T_univ ≤ (2 ^ L) * (T_star + 1)) :
    T_univ ≤ (2 ^ L) * T_star + 2 ^ L := by
  have h_exp : (2 ^ L) * (T_star + 1) = (2 ^ L) * T_star + 2 ^ L := by ring
  omega

theorem groupBW_thm3_goal3_k_lane_portfolio_schedule_arithmetic
    {K : ℕ} (T : Fin K → ℕ) (T_port : ℕ)
    (h_rr : ∀ i : Fin K, T_port ≤ K * (T i + 1)) :
    ∀ i : Fin K, T_port ≤ K * T i + K := by
  intro i
  have h := h_rr i
  have h_exp : K * (T i + 1) = K * T i + K := by ring
  omega

end ProjectC
