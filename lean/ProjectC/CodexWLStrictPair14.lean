import ProjectC.CodexFanoDonorProfilesV2
import Mathlib.Tactic

/-! Corrected one-dimensional colour-refinement counterexample *inside* the
proper-linear DEG4 class. The old seven-point SAT twin is not pair-linear.
Here both systems have fourteen points and fourteen edges and are 3-regular:
two disjoint Fano planes are UNSAT; the cyclic system `{i,i+1,i+3}` on Z/14
is SAT. Equal point/edge degrees make their incidence graphs indistinguishable
by 1-WL at every round. -/

namespace ProjectC

def twoFanoEdge14 (i : Fin 14) (p : Fin 3) : Fin 14 :=
  if h : i.val < 7 then
    ⟨(donorFanoEdge ⟨i.val, h⟩ p).val, by omega⟩
  else
    ⟨(donorFanoEdge ⟨i.val - 7, by omega⟩ p).val + 7, by omega⟩

def cyclicEdge14 (i : Fin 14) : Fin 3 → Fin 14
  | 0 => i
  | 1 => ⟨(i.val + 1) % 14, Nat.mod_lt _ (by decide)⟩
  | _ => ⟨(i.val + 3) % 14, Nat.mod_lt _ (by decide)⟩

def edgeHas14 (edge : Fin 3 → Fin 14) (v : Fin 14) : Bool :=
  (List.ofFn (fun p : Fin 3 => edge p == v)).any id

def pairCount14 (edge : Fin 14 → Fin 3 → Fin 14) (u v : Fin 14) : ℕ :=
  (Finset.univ.filter (fun i : Fin 14 =>
    edgeHas14 (edge i) u && edgeHas14 (edge i) v)).card

def degree14 (edge : Fin 14 → Fin 3 → Fin 14) (v : Fin 14) : ℕ :=
  (Finset.univ.filter (fun i : Fin 14 => edgeHas14 (edge i) v)).card

set_option maxRecDepth 100000 in
theorem two_fanos_are_three_regular :
    ∀ v : Fin 14, degree14 twoFanoEdge14 v = 3 := by decide

set_option maxRecDepth 100000 in
theorem cyclic14_is_three_regular :
    ∀ v : Fin 14, degree14 cyclicEdge14 v = 3 := by decide

set_option maxRecDepth 100000 in
theorem two_fanos_are_pair_linear :
    ∀ u v : Fin 14, u ≠ v → pairCount14 twoFanoEdge14 u v ≤ 1 := by decide

set_option maxRecDepth 100000 in
theorem cyclic14_is_pair_linear :
    ∀ u v : Fin 14, u ≠ v → pairCount14 cyclicEdge14 u v ≤ 1 := by decide

def cyclic14Witness (v : Fin 14) : Bool := (1587 : ℕ).testBit v.val

set_option maxRecDepth 100000 in
theorem cyclic14_has_proper_colouring :
    ∀ i : Fin 14, naeClauseCheck cyclic14Witness (cyclicEdge14 i) = true := by decide

theorem two_fanos_have_no_proper_colouring :
    ¬ ∃ a : Fin 14 → Bool,
      ∀ i : Fin 14, naeClauseCheck a (twoFanoEdge14 i) = true := by
  rintro ⟨a, ha⟩
  let a7 : Fin 7 → Bool := fun v => a ⟨v.val, by omega⟩
  apply donor_fano_full_is_unsatisfiable
  refine ⟨a7, ?_⟩
  intro i
  have h := ha (⟨i.val, by omega⟩ : Fin 14)
  simpa [a7, twoFanoEdge14, naeClauseCheck, i.isLt] using h

theorem strict_pair_has_equal_sizes_and_opposite_verdicts :
    (14 * 3 ≤ 4 * 14) ∧
    (¬ ∃ a : Fin 14 → Bool,
      ∀ i : Fin 14, naeClauseCheck a (twoFanoEdge14 i) = true) ∧
    (∃ a : Fin 14 → Bool,
      ∀ i : Fin 14, naeClauseCheck a (cyclicEdge14 i) = true) := by
  exact ⟨by omega, two_fanos_have_no_proper_colouring,
    ⟨cyclic14Witness, cyclic14_has_proper_colouring⟩⟩

end ProjectC
