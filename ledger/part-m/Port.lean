import PartM

namespace PartM.Port

/-- Bits orient the ten edges in lexicographic order 01,02,03,04,12,13,14,23,24,34.
A true bit directs the edge to the larger endpoint. -/
def rows (x : Fin 10 → Bool) : Fin 5 → List Bool :=
  ![[!x 0,!x 1,!x 2,!x 3], [x 0,!x 4,!x 5,!x 6], [x 1,x 4,!x 7,!x 8],
    [x 2,x 5,x 7,!x 9], [x 3,x 6,x 8,x 9]]

def cost (x : Fin 10 → Bool) : ℕ :=
  ∑ i, omittingCost 4 ((rows x i).count true)

theorem four_clauses (a b c d : Bool) :
    ([b||c||d, a||c||d, a||b||d, a||b||c].count false) =
    omittingCost 4 ([a,b,c,d].count true) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def extend (bit : Bool) : Fin 10 → Bool :=
  fun i => if i.val ∈ [0,1,4,5,7,8,9] then bit else !bit

theorem port_realized (b : Bool) : extend b 0 = b ∧ cost (extend b) = 0 := by
  cases b <;> decide +kernel

/-- Exactly one designated edge is observable outside each 20-clause core. -/
def joined {ι : Type*} [Fintype ι] (external : (ι → Bool) → ℕ)
    (x : ι → Fin 10 → Bool) := external (fun i => x i 0) + ∑ i, cost (x i)

/-- Every objective threshold is preserved on the designated ports, including
the zero threshold deciding SAT. -/
theorem threshold_iff {ι : Type*} [Fintype ι] (external : (ι → Bool) → ℕ) (d : ℕ) :
    (∃ x, joined external x ≤ d) ↔ ∃ b, external b ≤ d := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨_,(Nat.le_add_right _ _).trans h⟩
  · rintro ⟨b,h⟩
    refine ⟨fun i => extend (b i),?_⟩
    simpa only [joined,(port_realized _).1,(port_realized _).2,Finset.sum_const_zero,Nat.add_zero] using h

#print axioms threshold_iff
end PartM.Port
