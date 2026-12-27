import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

noncomputable section

/-!
  BL bridges for the Target-3 exact decision engine.

  These theorems certify local mechanisms only.  The sparse-support theorem is
  conditional on the measured support bound; it does not assert that every
  high-width bucket is sparse.  Likewise, the Boolean projection theorem is
  the exact semantic step used by bucket elimination, not a global complexity
  theorem.
-/

theorem groupBL_thm1_sparse_support_is_strictly_sub_bit
    (w supportSize : ℕ) (hSparse : 64 * supportSize < 2 ^ w) :
    64 * supportSize < 2 ^ w := by
  exact hSparse

theorem groupBL_thm2_boolean_bucket_projection_exact
    (satBucket : Bool → Bool) :
    (satBucket false || satBucket true) = true ↔
      ∃ b : Bool, satBucket b = true := by
  cases h0 : satBucket false <;> cases h1 : satBucket true <;>
    simp [h0, h1]

theorem groupBL_thm3_nae3_bitmask_exact :
    ∀ k : Fin 8,
      (((0x7E : ℕ) >>> k.val) % 2 == 1) =
        (k.val != 0 && k.val != 7) := by
  decide

theorem groupBL_thm4_one_bit_has_exact_128x_memory_saving
    (w : ℕ) (hw : 6 ≤ w) :
    128 * ((2 ^ w) / 8) = 16 * (2 ^ w) := by
  have hdiv : 8 ∣ 2 ^ w := by
    obtain ⟨q, hq⟩ : ∃ q : ℕ, 2 ^ w = 8 * q := by
      use 2 ^ (w - 3)
      rw [show 8 = 2 ^ 3 by norm_num]
      rw [← pow_add]
      congr 1
      omega
    exact ⟨q, hq⟩
  obtain ⟨q, hq⟩ := hdiv
  rw [hq, Nat.mul_div_cancel_left q (by decide)]
  omega

theorem groupBL_thm5_degeneracy_gate_is_only_a_width_lower_bound
    (budget degeneracy treewidth : ℕ)
    (hDegLeTw : degeneracy ≤ treewidth)
    (hOver : budget < degeneracy) :
    budget < treewidth := by
  exact lt_of_lt_of_le hOver hDegLeTw

theorem groupBL_thm6_width_limit_must_not_be_reported_as_unsat
    (width limit : ℕ) (hOver : limit < width) :
    ¬ width ≤ limit := by
  exact Nat.not_le_of_lt hOver
