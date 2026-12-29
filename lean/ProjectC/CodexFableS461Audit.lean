import Mathlib.Tactic

/-! In Fable S461, `conjunction_carries_no_arrow` takes proofs of A and B,
then states a disjunction whose first branch says that A ∧ B does not imply
A ↔ B. The first branch is impossible: once both propositions are proved,
their object-level biconditional follows. The theorem therefore cannot
establish independence between the mathematical facts represented by A/B.
Independence would require varying structures/models, not merely two true
propositions in the same context. -/

namespace ProjectC

theorem s461_conjunction_nonimplication_branch_impossible (A B : Prop) :
    ¬ ((A ∧ B) ∧ ¬ ((A ∧ B) → (A ↔ B))) := by
  rintro ⟨⟨hA, hB⟩, hnonimp⟩
  apply hnonimp
  intro _
  exact ⟨fun _ => hB, fun _ => hA⟩

end ProjectC
