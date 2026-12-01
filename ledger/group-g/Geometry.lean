import Mathlib.Tactic

namespace GroupG.Geometry

/-- After aligning all signs, u is the absolute value of the third mean.
The extra term εu in the chained residual is paid for by the product term. -/
theorem chained_corner (p prod pair triple ε u : ℝ)
    (hε : ε ≤ 1) (hu : 0 ≤ u) (hp : 1 + u ≤ prod)
    (hq : -(3*ε) ≤ pair) (hc : -(ε + ε*u) ≤ triple)
    (h : 8*p = prod + pair + triple) :
    (1-4*ε+(1-ε)*u)/8 ≤ p ∧ (1-4*ε)/8 ≤ p := by
  constructor
  · linarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr hε) hu]

theorem sign_product (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    1+c ≤ (1+a)*(1+b)*(1+c) := by
  have h : 1 ≤ (1+a)*(1+b) := by nlinarith [mul_nonneg ha hb]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) hc]

theorem chained_error (τ δ u ε : ℝ) (hτ : |τ| ≤ ε) (hδ : |δ| ≤ ε) :
    |τ+δ*u| ≤ ε+ε*|u| := by
  calc
    _ ≤ |τ| + |δ*u| := abs_add_le ..
    _ ≤ _ := by rw [abs_mul]; exact add_le_add hτ (mul_le_mul_of_nonneg_right hδ (abs_nonneg _))

/-- Integer Walsh inversion on three spins. Mass denominator is 512.
Pair numerators are all -2 (out of 64); triple numerator is -q. -/
def spin (n k : Nat) : Int := if n.testBit k then -1 else 1
def weight (q : Int) (n : Nat) : Int :=
  let a := spin n 0; let b := spin n 1; let c := spin n 2
  64 - 2*(a*b+a*c+b*c) - q*a*b*c

def moment (q : Int) (mask : Nat) : Int :=
  ((List.range 8).map (fun i => weight q i * (List.range 3 |>.map (fun k => if mask.testBit k then spin i k else 1) |>.prod))).sum

theorem sharp_laws : ∀ q ∈ ([2,3] : List Int),
    (∀ i ∈ List.range 8, 0 ≤ weight q i) ∧
    (List.range 8).map (moment q) = [512,0,0,-16,0,-16,-16,-8*q] ∧
    weight q 0 = 58-q := by decide +kernel

theorem direct_corner (p prod pair triple ε : ℝ) (hp : 1 ≤ prod)
    (hq : -(3*ε) ≤ pair) (hc : -ε ≤ triple) (h : 8*p = prod+pair+triple) :
    (1-4*ε)/8 ≤ p := by linarith

/-- Exactly which inequalities survive removal of mass a from a feasible point.
Each input is the slack of an affine constraint, inclusive of its constant term. -/
theorem strip_iff {ι : Type*} (mid atom : ι → ℝ) (a : ℝ) (ha : a < 1) :
    (∀ i, 0 ≤ (mid i - a*atom i)/(1-a)) ↔ ∀ i, a*atom i ≤ mid i := by
  simp only [le_div_iff₀ (sub_pos.mpr ha), zero_mul, sub_nonneg]

theorem strip_cost (m v w a : ℝ) (ha : 0<a) (hb : a<1)
    (h : m=a*v+(1-a)*w) (hv : m≤v) (hw : m≤w) : v=m ∧ w=m := by
  have hw' := mul_nonneg (le_of_lt (sub_pos.mpr hb)) (sub_nonneg.mpr hw)
  have hv' := mul_nonneg (le_of_lt ha) (sub_nonneg.mpr hv)
  constructor
  · by_contra! hn; nlinarith [mul_pos ha (sub_pos.mpr (lt_of_le_of_ne hv (Ne.symm hn)))]
  · by_contra! hn; nlinarith [mul_pos (sub_pos.mpr hb) (sub_pos.mpr (lt_of_le_of_ne hw (Ne.symm hn)))]

/-- Minimize x on [1/2,1]. Its optimum has positive mass on vertex 1.
Every positive stripping fraction ≤1/2 preserves nonnegative masses but violates the cut. -/
theorem active_cut_blocks (a : ℝ) (ha : 0<a) (ha' : a≤1/2) :
    0 ≤ (1/2-a)/(1-a) ∧ (1/2-a)/(1-a)<1/2 ∧
    (∀ x : ℝ, 1/2≤x → x≤1 → 1/2≤x) := by
  have hd : 0 < 1-a := by linarith
  exact ⟨div_nonneg (by linarith) hd.le,(div_lt_iff₀ hd).mpr (by linarith),fun _ h _ => h⟩
end GroupG.Geometry
