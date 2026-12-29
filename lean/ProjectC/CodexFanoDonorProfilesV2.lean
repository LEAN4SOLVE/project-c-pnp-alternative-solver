import ProjectC.CodexDeciderEncoding
import Mathlib.Tactic

/-! Finite boundary certificate for a Fano donor. The first draft of this
module failed because a case split asked `decide` to prove the invalid cases
`e=g` and `uPos=tPos` rather than discharging those hypotheses. This version
states the whole finite quantified assertion and lets the kernel check it. -/

namespace ProjectC

def donorFanoEdge (i : Fin 7) : Fin 3 → Fin 7 :=
  match i.1 with
  | 0 => ![0, 1, 2]
  | 1 => ![0, 3, 4]
  | 2 => ![0, 5, 6]
  | 3 => ![1, 3, 5]
  | 4 => ![1, 4, 6]
  | 5 => ![2, 3, 6]
  | _ => ![2, 4, 5]

def donorFanoProperExcept (e g : Fin 7) (a : Fin 7 → Bool) : Bool :=
  (List.ofFn (fun i : Fin 7 =>
    if i = e ∨ i = g then true else naeClauseCheck a (donorFanoEdge i))).all id

set_option maxRecDepth 100000 in
theorem donor_fano_full_is_unsatisfiable :
    ¬ ∃ a : Fin 7 → Bool,
      ∀ i : Fin 7, naeClauseCheck a (donorFanoEdge i) = true := by
  decide

set_option maxRecDepth 100000 in
theorem donor_fano_two_deletions_separate_each_freed_terminal :
    ∀ e g : Fin 7, e ≠ g →
      ∀ uPos tPos : Fin 3, uPos ≠ tPos →
        ∃ a : Fin 7 → Bool,
          donorFanoProperExcept e g a = true ∧
          a (donorFanoEdge e uPos) ≠ a (donorFanoEdge e tPos) := by
  decide

set_option maxRecDepth 100000 in
theorem donor_fano_puncture_has_both_root_colours :
    ∀ e : Fin 7, ∀ uPos : Fin 3, ∀ b : Bool,
      ∃ a : Fin 7 → Bool,
        donorFanoProperExcept e e a = true ∧
        a (donorFanoEdge e uPos) = b := by
  decide

set_option maxRecDepth 100000 in
theorem donor_fano_puncture_forces_constant_edge :
    ∀ e : Fin 7, ∀ a : Fin 7 → Bool,
      donorFanoProperExcept e e a = true →
        a (donorFanoEdge e 0) = a (donorFanoEdge e 1) ∧
        a (donorFanoEdge e 1) = a (donorFanoEdge e 2) := by
  decide

set_option maxRecDepth 100000 in
theorem donor_fano_two_deletions_separate_each_freed_terminal_oriented :
    ∀ e g : Fin 7, e ≠ g →
      ∀ uPos tPos : Fin 3, uPos ≠ tPos →
      ∀ b : Bool,
        ∃ a : Fin 7 → Bool,
          donorFanoProperExcept e g a = true ∧
          a (donorFanoEdge e uPos) = b ∧
          a (donorFanoEdge e tPos) ≠ b := by
  decide

end ProjectC
