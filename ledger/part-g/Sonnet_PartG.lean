import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Sonnet Part G: all-n blindness of the product-triangle closure on separated parity blocks,
and the parity cut that kills the same point.
-/
set_option linter.unusedVariables false
open Finset

namespace SonnetPartG

variable {α : Type*} [DecidableEq α]

/-- Pinned moments: `s A` on the blocks in `F`, zero elsewhere. -/
noncomputable def Y (F : Finset (Finset α)) (s : Finset α → ℝ) (S : Finset α) : ℝ :=
  if S ∈ F then s S else 0

theorem at_most_one (F : Finset (Finset α))
    (hsep : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → 4 ≤ (symmDiff A B).card)
    (P Q : Finset α) (hP : P ≠ ∅) (hQ : Q ≠ ∅) (hW : symmDiff P Q ≠ ∅)
    (cP : P.card ≤ 3) (cQ : Q.card ≤ 3) (cW : (symmDiff P Q).card ≤ 3) :
    ¬ (P ∈ F ∧ Q ∈ F) ∧ ¬ (P ∈ F ∧ symmDiff P Q ∈ F) ∧ ¬ (Q ∈ F ∧ symmDiff P Q ∈ F) := by
  have hPQ : P ≠ Q := fun h => hW (by simp [h])
  have hPW : P ≠ symmDiff P Q := by
    intro h
    apply hQ
    have : symmDiff P (symmDiff P Q) = Q := by simp
    rw [← h] at this; simpa using this.symm
  have hQW : Q ≠ symmDiff P Q := by
    intro h
    apply hP
    have : symmDiff Q (symmDiff P Q) = P := by rw [symmDiff_comm P Q]; simp
    rw [← h] at this; simpa using this.symm
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    have := hsep P h1 Q h2 hPQ; omega
  · rintro ⟨h1, h2⟩
    have := hsep P h1 _ h2 hPW
    have e : symmDiff P (symmDiff P Q) = Q := by simp
    rw [e] at this; omega
  · rintro ⟨h1, h2⟩
    have := hsep Q h1 _ h2 hQW
    have e : symmDiff Q (symmDiff P Q) = P := by rw [symmDiff_comm P Q]; simp
    rw [e] at this; omega

/-- Blindness for every n: the pinned point satisfies every product-triangle cut on coordinates of
size <= 3, whenever the pinned blocks are pairwise at symmetric distance >= 4. -/
theorem product_closure_blind (F : Finset (Finset α)) (s : Finset α → ℝ)
    (hs : ∀ A ∈ F, s A = 1 ∨ s A = -1)
    (hsep : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → 4 ≤ (symmDiff A B).card)
    (P Q : Finset α) (hP : P ≠ ∅) (hQ : Q ≠ ∅) (hW : symmDiff P Q ≠ ∅)
    (cP : P.card ≤ 3) (cQ : Q.card ≤ 3) (cW : (symmDiff P Q).card ≤ 3)
    (e1 e2 : ℝ) (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1) :
    e1 * Y F s P + e2 * Y F s Q - e1 * e2 * Y F s (symmDiff P Q) ≤ 1 := by
  obtain ⟨n1, n2, n3⟩ := at_most_one F hsep P Q hP hQ hW cP cQ cW
  by_cases a : P ∈ F
  · have b : Q ∉ F := fun h => n1 ⟨a, h⟩
    have c : symmDiff P Q ∉ F := fun h => n2 ⟨a, h⟩
    simp only [Y, a, b, c, if_true, if_false]
    rcases hs P a with h | h <;> rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;> simp [h]
  · by_cases b : Q ∈ F
    · have c : symmDiff P Q ∉ F := fun h => n3 ⟨b, h⟩
      simp only [Y, a, b, c, if_true, if_false]
      rcases hs Q b with h | h <;> rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;> simp [h]
    · by_cases c : symmDiff P Q ∈ F
      · simp only [Y, a, b, c, if_true, if_false]
        rcases hs _ c with h | h <;> rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;> simp [h]
      · simp [Y, a, b, c]

/-- The local table: uniform on the four spin triples of parity `s`.  Every moment of size 1 or 2
is 0, the triple moment is `s`, and the pattern of the wrong parity has probability 0. -/
theorem local_table (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let p : ℝ → ℝ → ℝ → ℝ := fun x y z => (1 + s * x * y * z) / 8
    (∀ x y z : ℝ, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) → (z = 1 ∨ z = -1) → 0 ≤ p x y z) ∧
    (∀ x y z : ℝ, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) → (z = 1 ∨ z = -1) → x * y * z = -s → p x y z = 0) ∧
    p 1 1 1 + p 1 1 (-1) + p 1 (-1) 1 + p 1 (-1) (-1) + p (-1) 1 1 + p (-1) 1 (-1) + p (-1) (-1) 1 + p (-1) (-1) (-1) = 1 ∧
    (p 1 1 1 + p 1 1 (-1) + p 1 (-1) 1 + p 1 (-1) (-1) - p (-1) 1 1 - p (-1) 1 (-1) - p (-1) (-1) 1 - p (-1) (-1) (-1) = 0) ∧
    (p 1 1 1 - p 1 1 (-1) + p 1 (-1) 1 - p 1 (-1) (-1) + p (-1) 1 1 - p (-1) 1 (-1) + p (-1) (-1) 1 - p (-1) (-1) (-1) = 0) ∧
    (p 1 1 1 - p 1 1 (-1) - p 1 (-1) 1 + p 1 (-1) (-1) - p (-1) 1 1 + p (-1) 1 (-1) + p (-1) (-1) 1 - p (-1) (-1) (-1) = s) := by
  intro p
  rcases hs with rfl | rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y z hx hy hz
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> norm_num [p]
    · intro x y z hx hy hz h
      simp only [p]; have : 1 * x * y * z = x * y * z := by ring
      rw [this, h]; norm_num
    all_goals norm_num [p]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y z hx hy hz
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> norm_num [p]
    · intro x y z hx hy hz h
      simp only [p]
      have : -1 * x * y * z = -(x * y * z) := by ring
      rw [this, h]; norm_num
    all_goals norm_num [p]

/-- Parity cut validity for every r: if the sign vector w has product -1 then sum w <= r - 2. -/
theorem parity_cut_valid {ι : Type*} [DecidableEq ι] (T : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ T, w i = 1 ∨ w i = -1) (hprod : ∏ i ∈ T, w i = -1) :
    ∑ i ∈ T, w i ≤ (T.card : ℝ) - 2 := by
  have hex : ∃ i ∈ T, w i = -1 := by
    by_contra h
    push_neg at h
    have : ∏ i ∈ T, w i = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      rcases hw i hi with h1 | h1
      · exact h1
      · exact absurd h1 (h i hi)
    rw [this] at hprod; norm_num at hprod
  obtain ⟨j, hj, hwj⟩ := hex
  rw [← Finset.add_sum_erase T w hj, hwj]
  have h1 : ∑ i ∈ T.erase j, w i ≤ ∑ i ∈ T.erase j, (1 : ℝ) := by
    apply Finset.sum_le_sum
    intro i hi
    rcases hw i (Finset.mem_of_mem_erase hi) with h | h <;> rw [h] <;> norm_num
  have h2 : ∑ i ∈ T.erase j, (1 : ℝ) = (T.card : ℝ) - 1 := by
    rw [Finset.sum_const, Finset.card_erase_of_mem hj, nsmul_eq_mul]
    have : 1 ≤ T.card := Finset.card_pos.mpr ⟨j, hj⟩
    push_cast [Nat.cast_sub this]; ring
  linarith

/-- The pinned point z_v = s_v with prod s_v = -1 violates the parity cut with t = s by exactly 2. -/
theorem pinned_violates_cut {ι : Type*} [DecidableEq ι] (T : Finset ι) (s : ι → ℝ)
    (hs : ∀ i ∈ T, s i = 1 ∨ s i = -1) (hprod : ∏ i ∈ T, s i = -1) (hT : T.Nonempty) :
    (T.card : ℝ) - 2 < ∑ i ∈ T, s i * s i := by
  have : ∑ i ∈ T, s i * s i = T.card := by
    rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ))]
    · simp
    · intro i hi; rcases hs i hi with h | h <;> rw [h] <;> norm_num
  rw [this]; linarith

end SonnetPartG
