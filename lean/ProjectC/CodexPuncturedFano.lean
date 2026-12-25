import ProjectC
import ProjectC.CodexGroupAU

/-!
Finite Boolean semantics of the six-clause punctured-Fano equality gadget.

These theorems close the local semantic gap used by the measured strict-DEG4
splitter: every satisfying gadget assignment has equal terminals, and every
terminal orientation has a satisfying extension.  They are local gadget facts;
the global split of an arbitrary formula still requires a separate assignment
map and ideal/degree transfer proof.
-/

def pfGadget (t₀ t₁ t₂ p q r s : Bool) : Prop :=
  cNAEAU t₀ p q = true ∧
  cNAEAU t₀ r s = true ∧
  cNAEAU t₁ p r = true ∧
  cNAEAU t₁ q s = true ∧
  cNAEAU t₂ p s = true ∧
  cNAEAU t₂ q r = true

theorem punctured_fano_gadget_forces_equal_terminals
    (t₀ t₁ t₂ p q r s : Bool) (h : pfGadget t₀ t₁ t₂ p q r s) :
    t₀ = t₁ ∧ t₁ = t₂ := by
  revert h
  cases t₀ <;> cases t₁ <;> cases t₂ <;>
    cases p <;> cases q <;> cases r <;> cases s <;>
      simp [pfGadget, cNAEAU]

theorem punctured_fano_gadget_has_extension_for_each_orientation
    (x : Bool) :
    ∃ p q r s : Bool, pfGadget x x x p q r s := by
  refine ⟨!x, x, !x, !x, ?_⟩
  cases x <;> simp [pfGadget, cNAEAU]

theorem punctured_fano_gadget_terminal_projection_iff
    (t₀ t₁ t₂ : Bool) :
    (∃ p q r s : Bool, pfGadget t₀ t₁ t₂ p q r s) ↔
      (t₀ = t₁ ∧ t₁ = t₂) := by
  constructor
  · rintro ⟨p, q, r, s, h⟩
    exact punctured_fano_gadget_forces_equal_terminals t₀ t₁ t₂ p q r s h
  · rintro ⟨h01, h12⟩
    subst t₁
    subst t₂
    exact punctured_fano_gadget_has_extension_for_each_orientation t₀
