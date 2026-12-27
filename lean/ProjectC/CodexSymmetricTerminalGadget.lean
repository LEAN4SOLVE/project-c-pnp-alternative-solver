import ProjectC.CodexPuncturedFano

noncomputable section

/-!
  The proposed “two degree-one terminals around one punctured-Fano core” is
  checked here exactly.  It realizes **equality**, not inequality: both
  terminal clauses see a pair of equal core terminals and therefore force the
  two external terminals to the same complement.  This is a useful correction
  to the ASI claim that the same construction immediately yields a symmetric
  (1,1) sign gadget.
-/

def symmetricTerminalEqualitySat
    (y z t₀ t₁ t₂ p q r s : Bool) : Prop :=
  pfGadget t₀ t₁ t₂ p q r s ∧
  cNAEAU y t₀ t₁ = true ∧
  cNAEAU z t₁ t₂ = true

theorem symmetricTerminalEquality_projection (y z : Bool) :
    (∃ t₀ t₁ t₂ p q r s : Bool,
      symmetricTerminalEqualitySat y z t₀ t₁ t₂ p q r s) ↔ y = z := by
  constructor
  · rintro ⟨t₀, t₁, t₂, p, q, r, s, hg, hy, hz⟩
    have hterm := punctured_fano_gadget_forces_equal_terminals
      t₀ t₁ t₂ p q r s hg
    rcases hterm with ⟨h01, h12⟩
    subst t₁
    subst t₂
    cases y <;> cases z <;> cases t₀ <;>
      simp [cNAEAU] at hy hz ⊢
  · intro hyz
    subst z
    obtain ⟨p, q, r, s, hg⟩ :=
      punctured_fano_gadget_has_extension_for_each_orientation (!y)
    have hneg : ∀ x : Bool, cNAEAU x (!x) (!x) = true := by
      intro x
      cases x <;> rfl
    exact ⟨!y, !y, !y, p, q, r, s, hg, hneg y, hneg y⟩

theorem symmetricTerminalEquality_is_not_sign :
    ¬ ((∃ t₀ t₁ t₂ p q r s : Bool,
      symmetricTerminalEqualitySat false true t₀ t₁ t₂ p q r s)) := by
  intro h
  have hproj := (symmetricTerminalEquality_projection false true).mp h
  cases hproj
