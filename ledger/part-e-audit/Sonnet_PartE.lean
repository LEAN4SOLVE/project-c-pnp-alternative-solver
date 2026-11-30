import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Sonnet (audit of the ASI Part E transmission): corrected and new theorems
Standalone, standard axioms only. Concrete witnesses are marked.
-/
set_option linter.unusedVariables false
open Finset

namespace SonnetPartE

/-- Correct form of ASI partE_thm2. A local distribution p on (e,u,v) vanishing on the four invalid
corners of the AND gate forces Y_e = (-1+Y_u+Y_v+Y_uv)/2. Index p_{abc}: a=e, b=u, c=v, true=+1. -/
theorem and_gate_moment
    (p000 p001 p010 p011 p100 p101 p110 p111 : ℝ)
    (hsum : p000 + p001 + p010 + p011 + p100 + p101 + p110 + p111 = 1)
    (h1 : p110 = 0) (h2 : p101 = 0) (h3 : p100 = 0) (h4 : p011 = 0) :
    let Ye := (p100+p101+p110+p111) - (p000+p001+p010+p011)
    let Yu := (p010+p011+p110+p111) - (p000+p001+p100+p101)
    let Yv := (p001+p011+p101+p111) - (p000+p010+p100+p110)
    let Yuv := (p000+p011+p100+p111) - (p001+p010+p101+p110)
    Ye = (-1 + Yu + Yv + Yuv) / 2 := by
  intro Ye Yu Yv Yuv
  simp only [Ye, Yu, Yv, Yuv]
  subst h1 h2 h3 h4
  linarith

/-- The ASI's hypotheses h1,h2,h3 of partE_thm2 do not imply its conclusion. -/
theorem asi_thm2_false :
    ∃ Ye Yu Yv Yuv Yeu Yev : ℝ,
      1 + Ye - Yu - Yeu = 0 ∧ 1 + Ye - Yv - Yev = 0 ∧ 1 - Ye - Yuv + Yeu + Yev = 0 ∧
      Ye ≠ (-1 + Yu + Yv + Yuv) / 2 :=
  ⟨-3, 0, 0, 0, -2, -2, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Pattern indicator: (1+s1x1)(1+s2x2)(1+s3x3)/8 is the indicator of x = s on spins. -/
theorem pattern_indicator (s1 s2 s3 x1 x2 x3 : ℤ)
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) (hs3 : s3 = 1 ∨ s3 = -1)
    (hx1 : x1 = 1 ∨ x1 = -1) (hx2 : x2 = 1 ∨ x2 = -1) (hx3 : x3 = 1 ∨ x3 = -1) :
    (1 + s1*x1) * (1 + s2*x2) * (1 + s3*x3) = if (s1 = x1 ∧ s2 = x2 ∧ s3 = x3) then 8 else 0 := by
  rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> rcases hs3 with rfl | rfl <;>
  rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;> rcases hx3 with rfl | rfl <;> simp

/-- Metric (triangle) cut valid on every spin triple. -/
theorem triangle_valid (x1 x2 x3 : ℝ) (h1 : x1 = 1 ∨ x1 = -1) (h2 : x2 = 1 ∨ x2 = -1)
    (h3 : x3 = 1 ∨ x3 = -1) : x1*x2 + x1*x3 - x2*x3 ≤ 1 := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> norm_num

/-- Group-energy identity of Phi_FQ6 (also of the spread variant). -/
theorem fq6_energy_identity (Y1 Y2 Y3 Y12 Y13 Y23 : ℝ) :
    (1 - Y1)/2 + (1 + Y1 - Y2 - Y12)/4 + (1 + Y1 - Y3 - Y13)/4 + (1 + Y2 + Y3 + Y23)/4
      = (5 - (Y12 + Y13 - Y23))/4 := by ring

/-- Spread FQ6: B on (x1,x2,x4), C on (x1,x3,x5), D on (x2,x3,x6), A on (x1,x7,x8). Explicit
pairwise-consistent point of the base body with total energy 1/2 < 1 (concrete witness). -/
def sg (b : Bool) : ℚ := if b then 1 else -1
def pA (_a _b _c : Bool) : ℚ := 1/8
def pB (a b _c : Bool) : ℚ := if a = b then 1/4 else 0
def pC (a b _c : Bool) : ℚ := if a = b then 1/4 else 0
def pD (a b _c : Bool) : ℚ := if a ≠ b then 1/4 else 0

def tot (p : Bool → Bool → Bool → ℚ) : ℚ := ∑ a, ∑ b, ∑ c, p a b c
def m1 (p : Bool → Bool → Bool → ℚ) (i : Fin 3) : ℚ :=
  ∑ a, ∑ b, ∑ c, p a b c * sg (match i with | 0 => a | 1 => b | 2 => c)
def m2 (p : Bool → Bool → Bool → ℚ) : ℚ := ∑ a, ∑ b, ∑ c, p a b c * sg a * sg b

theorem fq6_spread_witness_norm :
    tot pA = 1 ∧ tot pB = 1 ∧ tot pC = 1 ∧ tot pD = 1 ∧
    m1 pA 0 = 0 ∧ m1 pB 0 = 0 ∧ m1 pC 0 = 0 ∧ m1 pB 1 = 0 ∧ m1 pD 0 = 0 ∧ m1 pC 1 = 0 ∧ m1 pD 1 = 0 ∧
    m2 pB = 1 ∧ m2 pC = 1 ∧ m2 pD = -1 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
  simp [tot, m1, m2, pA, pB, pC, pD, sg] <;> norm_num

theorem fq6_spread_witness_energy :
    (∑ b, ∑ c, pA false b c) = 1/2 ∧
    (∑ c, pB true false c) = 0 ∧ (∑ c, pC true false c) = 0 ∧ (∑ c, pD true true c) = 0 := by
  refine ⟨?_,?_,?_,?_⟩ <;> (simp [pA, pB, pC, pD]) <;> norm_num

/-- That point violates the triangle cut, so the cut is not redundant here. -/
theorem fq6_spread_violates_triangle : ¬ ((1:ℚ) + 1 - (-1) ≤ 1) := by norm_num

/-- Corrected Manders-Adleman receipt (and the ASI's (17,575) is wrong). -/
theorem ma_roots :
    19 * 17^2 + 2310 * 573 = 1329121 ∧ 19 * 137^2 + 2310 * 421 = 1329121 ∧
    19 * 193^2 + 2310 * 269 = 1329121 ∧ 19 * 17^2 + 2310 * 575 ≠ 1329121 := by norm_num

theorem ma_roots_complete (x y : ℕ) (h : 19 * x^2 + 2310 * y = 1329121) :
    (x = 17 ∧ y = 573) ∨ (x = 137 ∧ y = 421) ∨ (x = 193 ∧ y = 269) := by
  have hx : x ≤ 264 := by nlinarith
  interval_cases x <;> omega

/-- |log A - log B| >= 1/A for 1 <= B < A (what ASI partE_thm8 was meant to say). -/
theorem log_gap (A B : ℕ) (hB : 1 ≤ B) (h : B < A) :
    (1 : ℝ) / A ≤ Real.log A - Real.log B := by
  have hBpos : (0:ℝ) < B := by exact_mod_cast hB
  have hAB : (B:ℝ) < A := by exact_mod_cast h
  have hApos : (0:ℝ) < A := by linarith
  have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < (A:ℝ)/B by positivity)
  rw [Real.log_div hApos.ne' hBpos.ne'] at h1
  have h2 : (1:ℝ)/A ≤ 1 - ((A:ℝ)/B)⁻¹ := by
    rw [inv_div, le_sub_iff_add_le, ← sub_nonneg]
    have : (1:ℝ) - (1 / A + B / A) = (A - B - 1) / A := by field_simp; ring
    have hnat : (B:ℝ) + 1 ≤ A := by exact_mod_cast h
    rw [this]; apply div_nonneg <;> linarith
  linarith

/-- Low-energy promise, general form: disjoint non-negative block energies of total <= E give any
sub-collection a total deficit 2*(its energy) <= 2E. -/
theorem lowEnergy_any_subset_deficit {ι : Type*} [DecidableEq ι] (e : ι → ℝ) (S T : Finset ι)
    (hnn : ∀ j, 0 ≤ e j) (hST : S ⊆ T) (E : ℝ) (hE : ∑ j ∈ T, e j ≤ E) :
    ∑ j ∈ S, 2 * e j ≤ 2 * E := by
  have : ∑ j ∈ S, e j ≤ ∑ j ∈ T, e j :=
    Finset.sum_le_sum_of_subset_of_nonneg hST (fun j _ _ => hnn j)
  rw [← Finset.mul_sum]; linarith

/-- The ASI's E-006 claim |ln(A/B)| >= 1/min(A,B) is false: A = 2, B = 1 gives ln 2 < 1. -/
theorem asi_min_inverse_false : Real.log 2 - Real.log 1 < 1 / ((min 2 1 : ℕ) : ℝ) := by
  have h := Real.log_lt_sub_one_of_pos (show (0:ℝ) < 2 by norm_num) (by norm_num)
  norm_num at h ⊢
  linarith

end SonnetPartE
