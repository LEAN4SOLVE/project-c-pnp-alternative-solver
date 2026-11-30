import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Sonnet Part F: defect calculus for product-triangle cuts and the elimination certificate
For every number of blocks and every finite certificate shape (no fixed sizes).
Defect of a signed moment: d = 1 - (signed moment) >= 0.
-/
set_option linter.unusedVariables false
open Finset

namespace SonnetPartF

/-- Product-triangle cut in defect form: defects are subadditive under symmetric difference.
(cut: a + b - c <= 1 with a = e1*Y(P), b = e2*Y(Q), c = e1*e2*Y(PΔQ)). -/
theorem defect_subadditive (a b c : ℝ) (h : a + b - c ≤ 1) : 1 - c ≤ (1 - a) + (1 - b) := by
  linarith

/-- Elimination certificate. T = the XOR blocks, a B = the defect of block B (energy of block B is
a B / 2).  For each nonempty sub-monomial u of the clause triple (7 of them, any index type U) the
pinned moment's defect d u is bounded by the defects of the blocks S u used to derive it.  If no
block is used by more than 4 of the u's, then clause energy E_c = 1 - (1/8) * sum_u d u plus the block
energies is at least 1. -/
theorem elimination_certificate {ι U : Type*} [DecidableEq ι] [Fintype U]
    (T : Finset ι) (a : ι → ℝ) (ha : ∀ B, 0 ≤ a B)
    (S : U → Finset ι) (hS : ∀ u, S u ⊆ T) (d : U → ℝ)
    (hd : ∀ u, d u ≤ ∑ B ∈ S u, a B)
    (hcount : ∀ B ∈ T, (Finset.univ.filter (fun u => B ∈ S u)).card ≤ 4)
    (Ec : ℝ) (hEc : Ec = 1 - (1/8) * ∑ u, d u) :
    1 ≤ (∑ B ∈ T, a B) / 2 + Ec := by
  have h1 : ∑ u, d u ≤ ∑ u, ∑ B ∈ S u, a B := Finset.sum_le_sum (fun u _ => hd u)
  have h2 : ∑ u, ∑ B ∈ S u, a B = ∑ B ∈ T, a B * ((Finset.univ.filter (fun u => B ∈ S u)).card : ℝ) := by
    have : ∀ u, ∑ B ∈ S u, a B = ∑ B ∈ T, if B ∈ S u then a B else 0 := by
      intro u
      rw [← Finset.sum_filter]
      congr 1
      ext B; simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨hS u h, h⟩, fun h => h.2⟩
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun B _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
  have h3 : ∑ B ∈ T, a B * ((Finset.univ.filter (fun u => B ∈ S u)).card : ℝ) ≤ ∑ B ∈ T, 4 * a B := by
    refine Finset.sum_le_sum (fun B hB => ?_)
    have : ((Finset.univ.filter (fun u => B ∈ S u)).card : ℝ) ≤ 4 := by exact_mod_cast hcount B hB
    nlinarith [ha B]
  rw [← Finset.mul_sum] at h3
  rw [hEc]
  linarith

/-- Concrete instance (4 variables, 4 parity blocks forcing all spins positive, one clause forbidding
the first three all positive): linarith derives total energy >= 1 from seven product-triangle cuts. -/
theorem gpt4_certificate
    (Y1 Y2 Y3 Y12 Y13 Y23 Y34 Y123 Y124 Y134 Y234 : ℝ)
    (c1 : Y123 + Y124 - Y34 ≤ 1) (c2 : Y134 + Y234 - Y12 ≤ 1) (c3 : Y124 + Y234 - Y13 ≤ 1)
    (c4 : Y124 + Y134 - Y23 ≤ 1) (c5 : Y123 + Y23 - Y1 ≤ 1) (c6 : Y123 + Y13 - Y2 ≤ 1)
    (c7 : Y123 + Y12 - Y3 ≤ 1)
    (b1 : 0 ≤ 1 - Y123) (b2 : 0 ≤ 1 - Y124) (b3 : 0 ≤ 1 - Y134) (b4 : 0 ≤ 1 - Y234) :
    1 ≤ (1 - Y123)/2 + (1 - Y124)/2 + (1 - Y134)/2 + (1 - Y234)/2
          + (1 + Y1 + Y2 + Y3 + Y12 + Y13 + Y23 + Y123)/8 := by
  linarith

/-- Pin propagation, exact form: two pinned monomials pin their symmetric difference. -/
theorem pin_propagation (e1 e2 yP yQ yW : ℝ) (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1)
    (hP : e1 * yP = 1) (hQ : e2 * yQ = 1) (hW : |yW| ≤ 1)
    (cut : e1 * yP + e2 * yQ - e1 * e2 * yW ≤ 1) : e1 * e2 * yW = 1 := by
  have h1 : 1 ≤ e1 * e2 * yW := by linarith
  have h2 : e1 * e2 * yW ≤ 1 := by
    have : |e1 * e2 * yW| ≤ 1 := by
      rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;> simpa [abs_mul] using hW
    exact (abs_le.mp this).2
  linarith

/-- Validity of the product-triangle cut on spins (all four sign patterns). -/
theorem product_triangle_valid (e1 e2 p q : ℝ) (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1)
    (hp : p = 1 ∨ p = -1) (hq : q = 1 ∨ q = -1) :
    e1 * p + e2 * q - e1 * e2 * (p * q) ≤ 1 := by
  rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;> rcases hp with rfl | rfl <;>
  rcases hq with rfl | rfl <;> norm_num

end SonnetPartF
