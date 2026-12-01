import Mathlib.Data.Finset.Card

namespace ResolutionInterface
/-- For a resolution pivot outside the backdoor, each parent loses that
    variable. Their union still has at most two outside variables. -/
theorem two_outside {V : Type} [DecidableEq V] (s t : Finset V) (p : V)
    (hs : s.card ≤ 2) (ht : t.card ≤ 2) (hps : p ∈ s) (hpt : p ∈ t) :
    ((s.erase p) ∪ (t.erase p)).card ≤ 2 := by
  have h := Finset.card_union_le (s.erase p) (t.erase p)
  rw [Finset.card_erase_of_mem hps, Finset.card_erase_of_mem hpt] at h
  omega
#print axioms ResolutionInterface.two_outside
end ResolutionInterface
