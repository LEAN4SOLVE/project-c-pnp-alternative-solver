import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Sonnet Part J (all n)

J-1  `closure_blind_of_closed`: a pinned family closed under symmetric differences of size <= 3
     (with multiplicative signs) satisfies every product-triangle cut.  Generalises Part G.
J-2  `defect_chain`: any point obeying the product-triangle cuts has subadditive signed defects, so a
     derivation tree of size-<=3 sets bounds the root defect by the multiplicity-weighted sum of the
     leaf (block) defects.
J-3  `conflict_energy_bound`: two derivations of one set with opposite signs, each block used at most
     kappa times in total, force  sum of block defects >= 2/kappa, i.e. XOR-block energy >= 1/kappa.
-/
set_option linter.unusedVariables false
open Finset

namespace SonnetPartJ

variable {α : Type*} [DecidableEq α]

noncomputable def Y (F : Finset (Finset α)) (s : Finset α → ℝ) (S : Finset α) : ℝ :=
  if S ∈ F then s S else 0

/-- Closure of a signed family under symmetric differences of size ≤ 3. -/
def Closed (F : Finset (Finset α)) (s : Finset α → ℝ) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (symmDiff A B).card ≤ 3 →
    symmDiff A B ∈ F ∧ s (symmDiff A B) = s A * s B

theorem closure_blind_of_closed (F : Finset (Finset α)) (s : Finset α → ℝ)
    (hs : ∀ A ∈ F, s A = 1 ∨ s A = -1) (hcl : Closed F s)
    (P Q : Finset α) (hP : P ≠ ∅) (hQ : Q ≠ ∅) (hW : symmDiff P Q ≠ ∅)
    (cP : P.card ≤ 3) (cQ : Q.card ≤ 3) (cW : (symmDiff P Q).card ≤ 3)
    (e1 e2 : ℝ) (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1) :
    e1 * Y F s P + e2 * Y F s Q - e1 * e2 * Y F s (symmDiff P Q) ≤ 1 := by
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
  have h12 : P ∈ F → Q ∈ F → symmDiff P Q ∈ F ∧ s (symmDiff P Q) = s P * s Q :=
    fun a b => hcl P a Q b hPQ cW
  have h13 : P ∈ F → symmDiff P Q ∈ F → Q ∈ F ∧ s Q = s P * s (symmDiff P Q) := by
    intro a c
    have e : symmDiff P (symmDiff P Q) = Q := by simp
    have := hcl P a _ c hPW (by rw [e]; exact cQ)
    rw [e] at this; exact this
  have h23 : Q ∈ F → symmDiff P Q ∈ F → P ∈ F ∧ s P = s Q * s (symmDiff P Q) := by
    intro b c
    have e : symmDiff Q (symmDiff P Q) = P := by rw [symmDiff_comm P Q]; simp
    have := hcl Q b _ c hQW (by rw [e]; exact cP)
    rw [e] at this; exact this
  by_cases a : P ∈ F <;> by_cases b : Q ∈ F <;> by_cases c : symmDiff P Q ∈ F
  · obtain ⟨_, hsw⟩ := h12 a b
    have hsP := hs P a
    have hsQ := hs Q b
    simp only [Y, a, b, c, if_true]
    rw [hsw]
    rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;>
      rcases hsP with h | h <;> rcases hsQ with h' | h' <;> rw [h, h'] <;> norm_num
  · exact absurd (h12 a b).1 c
  · exact absurd (h13 a c).1 b
  · have hsP := hs P a
    simp only [Y, a, b, c, if_true, if_false]
    rcases he1 with rfl | rfl <;> rcases hsP with h | h <;> rw [h] <;> norm_num
  · exact absurd (h23 b c).1 a
  · have hsQ := hs Q b
    simp only [Y, a, b, c, if_true, if_false]
    rcases he2 with rfl | rfl <;> rcases hsQ with h | h <;> rw [h] <;> norm_num
  · have hsW := hs _ c
    simp only [Y, a, b, c, if_true, if_false]
    rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;>
      rcases hsW with h | h <;> rw [h] <;> norm_num
  · simp only [Y, a, b, c, if_false]; norm_num

/-! ### J-2 / J-3 : defect chain and the conflict energy bound -/

def Cuts (Yv : Finset α → ℝ) : Prop :=
  ∀ P Q : Finset α, P ≠ ∅ → Q ≠ ∅ → symmDiff P Q ≠ ∅ →
    P.card ≤ 3 → Q.card ≤ 3 → (symmDiff P Q).card ≤ 3 →
    ∀ e1 e2 : ℝ, (e1 = 1 ∨ e1 = -1) → (e2 = 1 ∨ e2 = -1) →
      e1 * Yv P + e2 * Yv Q - e1 * e2 * Yv (symmDiff P Q) ≤ 1

inductive Der (G : Finset (Finset α)) (g : Finset α → ℝ) :
    Finset α → ℝ → (Finset α → ℝ) → Prop
  | base (B : Finset α) (hB : B ∈ G) (hne : B ≠ ∅) (hc : B.card ≤ 3) :
      Der G g B (g B) (fun C => if C = B then 1 else 0)
  | step {P Q : Finset α} {σ1 σ2 : ℝ} {c1 c2 : Finset α → ℝ}
      (h1 : Der G g P σ1 c1) (h2 : Der G g Q σ2 c2)
      (hne : symmDiff P Q ≠ ∅) (hc : (symmDiff P Q).card ≤ 3) :
      Der G g (symmDiff P Q) (σ1 * σ2) (fun C => c1 C + c2 C)

theorem Der.nonempty {G : Finset (Finset α)} {g : Finset α → ℝ} {S σ c}
    (h : Der G g S σ c) : S ≠ ∅ ∧ S.card ≤ 3 := by
  induction h with
  | base B hB hne hc => exact ⟨hne, hc⟩
  | step h1 h2 hne hc _ _ => exact ⟨hne, hc⟩

theorem Der.sign {G : Finset (Finset α)} {g : Finset α → ℝ}
    (hg : ∀ B ∈ G, g B = 1 ∨ g B = -1) {S σ c}
    (h : Der G g S σ c) : σ = 1 ∨ σ = -1 := by
  induction h with
  | base B hB hne hc => exact hg B hB
  | step h1 h2 hne hc ih1 ih2 =>
    rcases ih1 with rfl | rfl <;> rcases ih2 with rfl | rfl <;> simp

theorem defect_chain (G : Finset (Finset α)) (g : Finset α → ℝ)
    (hg : ∀ B ∈ G, g B = 1 ∨ g B = -1) (Yv : Finset α → ℝ) (hY : Cuts Yv)
    {S : Finset α} {σ : ℝ} {c : Finset α → ℝ} (h : Der G g S σ c) :
    1 - σ * Yv S ≤ ∑ B ∈ G, c B * (1 - g B * Yv B) := by
  induction h with
  | base B hB hne hc =>
    have : ∑ C ∈ G, (if C = B then (1:ℝ) else 0) * (1 - g C * Yv C) = 1 - g B * Yv B := by
      simp [Finset.sum_ite_eq', hB]
    rw [this]
  | @step P Q σ1 σ2 c1 c2 h1 h2 hne hc ih1 ih2 =>
    obtain ⟨hPne, hPc⟩ := h1.nonempty
    obtain ⟨hQne, hQc⟩ := h2.nonempty
    have cut := hY P Q hPne hQne hne hPc hQc hc σ1 σ2 (h1.sign hg) (h2.sign hg)
    have : ∑ B ∈ G, (c1 B + c2 B) * (1 - g B * Yv B)
        = ∑ B ∈ G, c1 B * (1 - g B * Yv B) + ∑ B ∈ G, c2 B * (1 - g B * Yv B) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intros; ring
    rw [this]
    nlinarith [cut, ih1, ih2]

theorem conflict_energy_bound (G : Finset (Finset α)) (g : Finset α → ℝ)
    (hg : ∀ B ∈ G, g B = 1 ∨ g B = -1) (Yv : Finset α → ℝ) (hY : Cuts Yv)
    (hbd : ∀ S, Yv S ≤ 1 ∧ -1 ≤ Yv S)
    {S : Finset α} {σ : ℝ} {c1 c2 : Finset α → ℝ}
    (h1 : Der G g S σ c1) (h2 : Der G g S (-σ) c2)
    (κ : ℝ) (hκ : ∀ B ∈ G, c1 B + c2 B ≤ κ) :
    2 ≤ κ * ∑ B ∈ G, (1 - g B * Yv B) := by
  have d1 := defect_chain G g hg Yv hY h1
  have d2 := defect_chain G g hg Yv hY h2
  have hnn : ∀ B ∈ G, 0 ≤ 1 - g B * Yv B := by
    intro B hB
    obtain ⟨u, l⟩ := hbd B
    rcases hg B hB with h | h <;> rw [h] <;> linarith
  have key : ∑ B ∈ G, c1 B * (1 - g B * Yv B) + ∑ B ∈ G, c2 B * (1 - g B * Yv B)
      ≤ κ * ∑ B ∈ G, (1 - g B * Yv B) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro B hB
    have := hκ B hB
    have := hnn B hB
    nlinarith
  nlinarith [d1, d2, key]

end SonnetPartJ
