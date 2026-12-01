import Mathlib.Tactic

/-! Second-moment estimate for short factor-graph cycles. The polynomial
minorant below includes the zero-count outcome. -/
namespace GroupFRandom
open Finset

theorem collision_probability {Ω : Type*} [Fintype Ω] (p z : Ω → ℝ) (μ : ℝ)
    (hn : ∀ w, 0 ≤ p w) (hm : 0 ≤ μ)
    (mean : ∑ w, p w * z w = μ) (second : ∑ w, p w * (z w)^2 ≤ μ+μ^2) :
    μ/(1+μ) ≤ ∑ w, p w * (if z w=0 then 0 else 1) := by
  let a := 1+μ
  have ha : 0 < a := by dsimp [a]; linarith
  have minor (w : Ω) : 2*a*z w-(z w)^2 ≤ a^2 * (if z w=0 then 0 else 1) := by
    by_cases h : z w=0
    · simp [h]
    · simp [h]; nlinarith [sq_nonneg (a-z w)]
  have weighted := Finset.sum_le_sum (s := Finset.univ)
    (fun w _ => mul_le_mul_of_nonneg_left (minor w) (hn w))
  have lhs : ∑ w, p w * (2*a*z w-(z w)^2) = 2*a*μ - ∑ w, p w*(z w)^2 := by
    rw [← mean, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro w _; ring
  have rhs : ∑ w, p w * (a^2 * (if z w=0 then 0 else 1)) =
      a^2 * ∑ w, p w * (if z w=0 then 0 else 1) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro w _; ring
  rw [lhs,rhs] at weighted
  change μ/a ≤ _
  apply (div_le_iff₀ ha).2
  apply (mul_le_mul_iff_of_pos_right ha).mp
  dsimp [a] at weighted ha ⊢
  nlinarith

/-- Three choices of the shared pair, n-3 choices of the new third vertex,
    applied to each of m choose 2 unordered pairs of row indices. -/
theorem overlap_mean (n m : ℝ) (hn : 3 ≤ n) :
    m*(m-1)/2 * (3*(n-3)/(n*(n-1)*(n-2)/6)) =
      9*m*(m-1)*(n-3)/(n*(n-1)*(n-2)) := by
  have n0 : n ≠ 0 := by linarith
  have n1 : n-1 ≠ 0 := by linarith
  have n2 : n-2 ≠ 0 := by linarith
  field_simp
  ring

#print axioms collision_probability
#print axioms overlap_mean
end GroupFRandom
