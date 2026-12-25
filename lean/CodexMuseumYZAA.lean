import ProjectC

/-!
Independent kernel checks extracted from the museum artifacts `ASI_GroupY`,
`ASI_GroupZ`, and `ASI_GroupAA`.  These are deliberately local statements:
the quadratic NAE factorization and spin invariant are proved, while no global
degree-2/3 completeness claim is smuggled in from them.
-/

def museumNAE (b₀ b₁ b₂ : Bool) : Bool := (b₀ != b₁) || (b₁ != b₂)

def museumQuadratic (x₁ x₂ x₃ : Bool) : Bool :=
  x₁ ^^ x₂ ^^ x₃ ^^ (x₁ && x₂) ^^ (x₂ && x₃) ^^ (x₁ && x₃)

theorem museum_nae_quadratic_exact
    (x₁ x₂ x₃ : Bool) :
    museumNAE x₁ x₂ x₃ = museumQuadratic x₁ x₂ x₃ := by
  cases x₁ <;> cases x₂ <;> cases x₃ <;> rfl

theorem museum_nae_violation_is_two_affine_factors
    (x₁ x₂ x₃ : Bool) :
    (!museumNAE x₁ x₂ x₃) =
      ((!(x₁ ^^ x₂)) && (!(x₂ ^^ x₃))) := by
  cases x₁ <;> cases x₂ <;> cases x₃ <;> rfl

theorem museum_nae_affine_syzygies
    (x₁ x₂ x₃ : Bool) :
    ((x₁ ^^ x₂) && (!museumNAE x₁ x₂ x₃)) = false ∧
    ((x₂ ^^ x₃) && (!museumNAE x₁ x₂ x₃)) = false ∧
    ((x₁ ^^ x₃) && (!museumNAE x₁ x₂ x₃)) = false := by
  cases x₁ <;> cases x₂ <;> cases x₃ <;> decide

theorem museum_nae_spin_square_mod_eight
    (b₁ b₂ b₃ : Bool) :
    let s₁ : ℤ := if b₁ then 1 else -1
    let s₂ : ℤ := if b₂ then 1 else -1
    let s₃ : ℤ := if b₃ then 1 else -1
    let viol : ℤ := if museumNAE b₁ b₂ b₃ then 0 else 1
    (s₁ + s₂ + s₃) ^ 2 = 1 + 8 * viol := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> decide

theorem museum_observable_factor_theorem
    {Inst Obs : Type*}
    (ans : Inst → Bool) (φ : Inst → Obs) :
    (∃ g : Obs → Bool, ∀ x : Inst, g (φ x) = ans x) ↔
    (∀ x y : Inst, φ x = φ y → ans x = ans y) := by
  constructor
  · rintro ⟨g, hg⟩ x y hxy
    rw [← hg x, ← hg y, hxy]
  · intro hfiber
    classical
    refine ⟨fun o => if h : ∃ x : Inst, φ x = o then ans (Classical.choose h) else false, ?_⟩
    intro x
    have hx : ∃ y : Inst, φ y = φ x := ⟨x, rfl⟩
    dsimp
    by_cases h : ∃ y : Inst, φ y = φ x
    · simp only [h, ↓reduceDIte]
      exact hfiber (Classical.choose h) x (Classical.choose_spec h)
    · exact False.elim (h hx)
