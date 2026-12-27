import ProjectC
import Mathlib.Tactic

noncomputable section

/-! Polarity/closure facts from the cross-author weight-{1,4} audit.

These theorems separate what can be represented as a projection of a globally
complement-closed NAE relation from what cannot.  They do not by themselves
prove that every strict-DEG4 compilation needs a particular number of gadgets;
that quantitative occurrence argument remains a separate target. -/

theorem nae_clause_complement_closed (a b c : Bool) :
    (¬ (a = b ∧ b = c)) ↔ (¬ (!a = !b ∧ !b = !c)) := by
  cases a <;> cases b <;> cases c <;> decide

def codexWeight4 (a b c d : Bool) : ℕ :=
  (if a then 1 else 0) + (if b then 1 else 0) +
  (if c then 1 else 0) + (if d then 1 else 0)

def codexWeight14 (a b c d : Bool) : Prop :=
  codexWeight4 a b c d = 1 ∨ codexWeight4 a b c d = 4

theorem weight14_not_complement_closed :
    codexWeight14 true false false false ∧
      ¬ codexWeight14 (!true) (!false) (!false) (!false) := by
  unfold codexWeight14 codexWeight4
  norm_num

theorem weight_exactly_two_complement_closed (a b c d : Bool) :
    codexWeight4 a b c d = 2 ↔
      codexWeight4 (!a) (!b) (!c) (!d) = 2 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem not_closed_relation_is_not_a_closed_projection
    {X Y : Type*} (P : X → Prop) (R : X → Y → Prop)
    (cx : X → X) (cy : Y → Y)
    (hR : ∀ x y, R x y → R (cx x) (cy y))
    (hproj : ∀ x, P x ↔ ∃ y, R x y)
    (x₀ : X) (h_sat : P x₀) (h_complement_unsat : ¬ P (cx x₀)) : False := by
  apply h_complement_unsat
  rw [hproj] at h_sat ⊢
  obtain ⟨y, hy⟩ := h_sat
  exact ⟨cy y, hR x₀ y hy⟩

def codexNAE4 (a b c d : Bool) : Bool :=
  (a != b) || (b != c) || (c != d)

def codexNAE3 (a b c : Bool) : Bool :=
  (a != b) || (b != c)

theorem nae4_has_signed_auxiliary_compilation (a b c d : Bool) :
    ((∃ y : Bool,
      codexNAE3 a b y = true ∧ codexNAE3 c d (!y) = true) ↔
      codexNAE4 a b c d = true) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide
