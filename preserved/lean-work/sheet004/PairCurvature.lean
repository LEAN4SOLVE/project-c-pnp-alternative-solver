import Init

namespace Sheet004

/-- Integer-scaled quadratic form of a symmetric two-coordinate block with
zero diagonal, restricted to directions (1,1) and (1,-1). -/
def pairCurvature (cross : Int) (sameSign : Bool) : Int :=
  if sameSign then cross + cross else -(cross + cross)

theorem pairCurvature_min (cross : Int) :
    min (pairCurvature cross true) (pairCurvature cross false) =
      -(2 * (cross.natAbs : Int)) := by
  cases cross <;> simp [pairCurvature, Int.natAbs] <;> omega

theorem pairCurvature_escape_iff (cross : Int) :
    (∃ sameSign, pairCurvature cross sameSign < 0) ↔ cross ≠ 0 := by
  constructor
  · rintro ⟨s, hs⟩ rfl
    cases s <;> simp [pairCurvature] at hs
  · intro h
    by_cases hn : cross < 0
    · exact ⟨true, by simp [pairCurvature]; omega⟩
    · exact ⟨false, by simp [pairCurvature]; omega⟩

end Sheet004
