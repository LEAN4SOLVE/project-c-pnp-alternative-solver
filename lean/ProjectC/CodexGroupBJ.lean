import ProjectC.CodexPuncturedFano
import ProjectC.CodexNAE4SignCompilation

noncomputable section

namespace ProjectC

/-!
  The ASI's corrected symmetric sign construction, checked at the semantic
  level.  Two punctured-Fano cores force their three terminals equal; one
  degree-one NAE terminal is attached to each core; and the existing split-Fano
  sign gadget bridges the two core terminals.  This is a local projection
  theorem.  Incidence counts for a concrete clause list are recorded
  separately and are not silently inferred from the projection theorem.
-/

def genuineSymmetricSignSat
    (y z a₀ a₁ a₂ b₀ b₁ b₂
      p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂
      h₁ h₂ h₃ h₄ h₅ h₆ : Bool) : Prop :=
  pfGadget a₀ a₁ a₂ p₁ q₁ r₁ s₁ ∧
  pfGadget b₀ b₁ b₂ p₂ q₂ r₂ s₂ ∧
  cNAEAU y a₀ a₁ = true ∧
  cNAEAU z b₀ b₁ = true ∧
  fanoSplitSat a₂ b₂ h₁ h₂ h₃ h₄ h₅ h₆

theorem genuine_symmetric_sign_projection (y z : Bool) :
    (∃ a₀ a₁ a₂ b₀ b₁ b₂
      p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂
      h₁ h₂ h₃ h₄ h₅ h₆ : Bool,
      genuineSymmetricSignSat y z a₀ a₁ a₂ b₀ b₁ b₂
        p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ h₁ h₂ h₃ h₄ h₅ h₆) ↔ y ≠ z := by
  constructor
  · rintro ⟨a₀, a₁, a₂, b₀, b₁, b₂,
      p₁, q₁, r₁, s₁, p₂, q₂, r₂, s₂,
      h₁, h₂, h₃, h₄, h₅, h₆, hsat⟩
    rcases hsat with ⟨hpf₁, hpf₂, hy, hz, hbridge⟩
    have ha := punctured_fano_gadget_forces_equal_terminals
      a₀ a₁ a₂ p₁ q₁ r₁ s₁ hpf₁
    have hb := punctured_fano_gadget_forces_equal_terminals
      b₀ b₁ b₂ p₂ q₂ r₂ s₂ hpf₂
    have hne : a₂ ≠ b₂ :=
      (fanoSplit_projection a₂ b₂).mp ⟨h₁, h₂, h₃, h₄, h₅, h₆, hbridge⟩
    rcases ha with ⟨ha₀₁, ha₁₂⟩
    rcases hb with ⟨hb₀₁, hb₁₂⟩
    subst a₁
    subst a₂
    subst b₁
    subst b₂
    cases y <;> cases z <;> cases a₀ <;> cases b₀ <;>
      simp [cNAEAU] at hy hz hne ⊢
  · intro hyz
    obtain ⟨p₁, q₁, r₁, s₁, hpf₁⟩ :=
      punctured_fano_gadget_has_extension_for_each_orientation (!y)
    obtain ⟨p₂, q₂, r₂, s₂, hpf₂⟩ :=
      punctured_fano_gadget_has_extension_for_each_orientation (!z)
    have hneg : ∀ x : Bool, cNAEAU x (!x) (!x) = true := by
      intro x
      cases x <;> rfl
    have hne : (!y : Bool) ≠ !z := by
      intro heq
      apply hyz
      cases y <;> cases z <;> simp at heq ⊢
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, hbridge⟩ :=
      (fanoSplit_projection (!y) (!z)).mpr hne
    exact ⟨!y, !y, !y, !z, !z, !z,
      p₁, q₁, r₁, s₁, p₂, q₂, r₂, s₂,
      h₁, h₂, h₃, h₄, h₅, h₆,
      ⟨hpf₁, hpf₂, hneg y, hneg z, hbridge⟩⟩

end ProjectC
