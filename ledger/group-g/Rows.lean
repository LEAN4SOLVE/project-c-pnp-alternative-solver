import Mathlib.Tactic
import Inference

namespace GroupG.Rows
open GroupG.Inference

/-- Truth-table identity for an omit-one row. Under four independent Bernoulli
bits, the multilinear extension of the corner identity is the same polynomial. -/
theorem omission_identity (a b c d : ℝ) :
    a+b+c+d+(1-b)*(1-c)*(1-d)+(1-a)*(1-c)*(1-d)+
      (1-a)*(1-b)*(1-d)+(1-a)*(1-b)*(1-c) =
    2+2*(1-a)*(1-b)*(1-c)*(1-d) +
      (1-a)*b*c*d+a*(1-b)*c*d+a*b*(1-c)*d+a*b*c*(1-d)+2*a*b*c*d := by ring
theorem printed_identity_fails : (4:ℚ) ≠ 2+2*0+4*(3-4) := by norm_num

/-- Local single-clause inequality with unit penalty, lifted by taking expectations. -/
theorem clause_corner (a b c : Bool) :
    1 ≤ a.toNat+b.toNat+c.toNat+loss (a||b||c) := by decide +revert

theorem local_row_bound (d s e : ℝ) (hd : 2≤d) (he : 0≤e)
    (h : d≤(d-1)*s+e) : d/(d-1)≤s+e := by
  apply (div_le_iff₀ (show 0<d-1 by linarith)).mpr
  nlinarith [mul_nonneg (show 0≤d-2 by linarith) he]

/-- Three singleton-true outcomes, each of mass one third, on each triple.
The overlap of any two tables has masses 1/3 at 00, 01, 10 and zero at 11. -/
def singletonTable (a b c : Bool) : Nat := if a.toNat+b.toNat+c.toNat=1 then 1 else 0
theorem local_witness :
    (∀ a b : Bool, singletonTable a b false+singletonTable a b true =
      (if a && b then 0 else 1)) ∧ singletonTable false false false=0 ∧
    (4:ℚ)/3+0 < 2 ∧ (2:ℚ)/3+2/3+2/3=2 := by
  refine ⟨?_,rfl,by norm_num,by norm_num⟩; decide
theorem sharp_deficit (d : ℝ) (hd : 2≤d) :
    2-d/(d-1)=(d-2)/(d-1) := by
  have hn : d-1 ≠ 0 := by linarith
  field_simp [hn]; ring

def splitLoss (a b c p : Bool) := loss (a||b||p) + loss (a||c||(!p))
theorem bestPivot (a b c : Bool) :
    splitLoss a b c (!(a||b)) = loss (a||b||c) ∧
    ∀ p, loss (a||b||c) ≤ splitLoss a b c p := by decide +revert

/-- The same port assignment is kept in both directions, for any finite set
of gadgets, any shared original variables, and any external objective. -/
theorem private_pivots {X ι : Type*} [Fintype ι]
    (a b c : X → ι → Bool) (external : X → Nat) (x : X) (budget : Nat) :
    (∃ p : ι → Bool, external x + ∑ i, splitLoss (a x i) (b x i) (c x i) (p i) ≤ budget) ↔
    external x + ∑ i, loss (a x i || b x i || c x i) ≤ budget := by
  constructor
  · rintro ⟨p,h⟩
    exact le_trans (Nat.add_le_add_left (Finset.sum_le_sum fun i _ =>
      (bestPivot (a x i) (b x i) (c x i)).2 (p i)) _) h
  · intro h
    refine ⟨fun i => !(a x i || b x i),?_⟩
    have eqn (i : ι) := (bestPivot (a x i) (b x i) (c x i)).1
    simpa only [eqn] using h

/-- If two strict ternaries share only their pivot, a non-tautological
resolvent has four distinct remaining variables and width-three closure cannot add it. -/
theorem cross_width {α} [DecidableEq α] (s t : Finset α) (v : α)
    (hs : s.card=3) (ht : t.card=3) (hi : (s∩t).card≤1) :
    4 ≤ ((s∪t).erase v).card := by
  have he := Finset.card_union_add_card_inter s t
  by_cases hv : v ∈ s∪t
  · rw [Finset.card_erase_of_mem hv]; omega
  · rw [Finset.erase_eq_of_notMem hv]; omega
end GroupG.Rows
