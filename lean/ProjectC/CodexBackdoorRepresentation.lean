import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

noncomputable section

/-!
  Formal backdoor layer for the machine-target question.

  A backdoor is a set of coordinates whose assignments are enumerated and
  whose residual instances are handed to a second exact solver.  The key point
  is deliberately modest but important: the exhaustive decomposition is
  semantically exact, while its polynomiality requires an explicit bound on
  `2^|B|` and on the residual solver.  A backdoor measured in one encoding is
  not automatically a theorem about every semantically equivalent encoding.
-/

def Assignment (n : ℕ) := Fin n → Bool

def backdoorCompletion
    {n b : ℕ} (embed : Fin b → Fin n) (choice : Fin b → Bool)
    (a : Assignment n) : Prop :=
  ∀ i : Fin b, a (embed i) = choice i

def backdoorResidual
    {n b : ℕ} (P : Assignment n → Prop)
    (embed : Fin b → Fin n) (choice : Fin b → Bool) : Prop :=
  ∃ a : Assignment n, backdoorCompletion embed choice a ∧ P a

/-- Enumerating every assignment to a proposed backdoor is an exact semantic
    decomposition.  This theorem does not claim that the backdoor is small. -/
theorem backdoor_exhaustive_decomposition
    {n b : ℕ} (P : Assignment n → Prop) (embed : Fin b → Fin n) :
    (∃ a : Assignment n, P a) ↔
      ∃ choice : Fin b → Bool, backdoorResidual P embed choice := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun i => a (embed i), a, ?_, ha⟩
    intro i
    rfl
  · rintro ⟨choice, a, _, ha⟩
    exact ⟨a, ha⟩

/-- If each residual branch costs at most `C`, exhaustive backdoor branching
    costs at most `2^b * C`.  The factor is exact at the abstract operation
    level; any implementation-specific overhead must be added separately. -/
theorem backdoor_branch_cost
    (b C : ℕ) :
  (2 ^ b) * C = (Finset.univ : Finset (Fin b → Bool)).card * C := by
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

/-- A sufficient polynomiality certificate for a backdoor plan: a bound on the
    number of branches plus a bound on the residual solver cost. -/
theorem backdoor_polynomial_cost
    (n b k C : ℕ) (h_branches : 2 ^ b ≤ n ^ k) :
    (2 ^ b) * C ≤ (n ^ k) * C := by
  exact Nat.mul_le_mul_right C h_branches

/-- The commonly used logarithmic-backdoor condition is useful only through
    the concrete inequality `2^b ≤ n^k`; this theorem keeps that obligation
    explicit rather than smuggling a real-log estimate into a runtime claim. -/
theorem backdoor_log_condition_is_the_required_bridge
    (n b k C : ℕ) (h_exp : 2 ^ b ≤ n ^ k) :
    (2 ^ b) * C ≤ (n ^ k) * C :=
  backdoor_polynomial_cost n b k C h_exp

def SemanticallyEquivalent {α : Type*} (P Q : α → Prop) : Prop :=
  ∀ x, P x ↔ Q x

theorem semantic_equivalence_preserves_existence
    {α : Type*} {P Q : α → Prop} (h : SemanticallyEquivalent P Q) :
    (∃ x, P x) ↔ (∃ x, Q x) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (h x).mp hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, (h x).mpr hx⟩

/- A representation change preserves satisfiability when it is semantically
   equivalent, but the theorem intentionally says nothing about width, table
   size, or construction cost.  Those are additional obligations in the
   physical-machine target. -/
theorem representation_change_preserves_only_semantics
    {α : Type*} {P Q : α → Prop} (h : SemanticallyEquivalent P Q) :
    (∃ x, P x) ↔ (∃ x, Q x) :=
  semantic_equivalence_preserves_existence h

end
