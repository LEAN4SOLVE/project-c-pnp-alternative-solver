import Mathlib.Tactic

/-! Pair-complete Boolean projections need not have balanced pair moments.
NAE on the four triples of four bits has six models, all of Hamming weight two. -/
namespace GroupFPair

def two (x : Fin 4 → Bool) := ((List.ofFn x).count true == 2)
def nae (a b c : Bool) := !((a == b) && (b == c))
def accepted (x : Fin 4 → Bool) :=
  nae (x 0) (x 1) (x 2) && nae (x 0) (x 1) (x 3) &&
  nae (x 0) (x 2) (x 3) && nae (x 1) (x 2) (x 3)

theorem models (x : Fin 4 → Bool) : accepted x = two x := by decide +revert
theorem pair_complete (i j : Fin 4) (a b : Bool) (distinct : i ≠ j) :
    ∃ x : Fin 4 → Bool, accepted x = true ∧ x i = a ∧ x j = b := by decide +revert

/-- Sum of the all-plus and all-minus atom masses in one triple. -/
theorem antipodes (singles pairs cubic : ℝ) :
    (1+singles+pairs+cubic)/8 + (1-singles+pairs-cubic)/8 = (1+pairs)/4 := by ring

/-- Each pair occurs in two of the four triples. E counts the eight clauses. -/
theorem nonzero_bias (p q r s t u E : ℝ)
    (price : E = (1+p+q+s)/4 + (1+p+r+t)/4 + (1+q+r+u)/4 + (1+s+t+u)/4) :
    p+q+r+s+t+u = 2*E-2 ∧
    (p ≤ (E-1)/3 ∨ q ≤ (E-1)/3 ∨ r ≤ (E-1)/3 ∨ s ≤ (E-1)/3 ∨
     t ≤ (E-1)/3 ∨ u ≤ (E-1)/3) := by
  constructor
  · linarith
  · by_contra! h; obtain ⟨_,_,_,_,_,_⟩ := h; linarith

def spin (b : Bool) : Int := if b then 1 else -1
def modelList := (Finset.univ : Finset (Fin 4 → Bool)).filter (fun x => accepted x)
theorem uniform_attains : modelList.card = 6 ∧ ∀ i j : Fin 4, i ≠ j →
    ∑ x ∈ modelList, (spin (x i) * spin (x j)) = -2 := by decide +kernel

#print axioms models
#print axioms pair_complete
#print axioms nonzero_bias
#print axioms uniform_attains
end GroupFPair
