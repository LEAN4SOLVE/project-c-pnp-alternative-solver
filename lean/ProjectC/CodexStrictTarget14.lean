import ProjectC.CodexWLStrictPair14
import Mathlib.Tactic

/-! A concrete strict target predicate, with all of the syntactic conjuncts
visible, for the opposite-verdict 14-point pair. Both instances lie in the
broader degree-at-most-four class but strictly below DDD24's 4-regular
equality boundary. The boundary subclass proves hardness of the broader
class; it is not its definition. -/

namespace ProjectC

def StrictTarget14 (edge : Fin 14 → Fin 3 → Fin 14) : Prop :=
  (∀ i : Fin 14, Function.Injective (edge i)) ∧
  (∀ u v : Fin 14, u ≠ v → pairCount14 edge u v ≤ 1) ∧
  (∀ v : Fin 14, degree14 edge v ≤ 4) ∧
  3 * 14 ≤ 4 * 14

theorem two_fanos_in_strict_target14 :
    StrictTarget14 twoFanoEdge14 := by
  refine ⟨by decide, two_fanos_are_pair_linear, ?_, by omega⟩
  intro v
  rw [two_fanos_are_three_regular v]
  omega

theorem cyclic14_in_strict_target14 :
    StrictTarget14 cyclicEdge14 := by
  refine ⟨by decide, cyclic14_is_pair_linear, ?_, by omega⟩
  intro v
  rw [cyclic14_is_three_regular v]
  omega

theorem strict_target14_has_members_off_ddd24_boundary :
    StrictTarget14 twoFanoEdge14 ∧
    StrictTarget14 cyclicEdge14 ∧
    3 * 14 ≠ 4 * 14 := by
  exact ⟨two_fanos_in_strict_target14,
    cyclic14_in_strict_target14, by omega⟩

end ProjectC
