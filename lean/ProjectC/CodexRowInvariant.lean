import ProjectC

/-!
Kernel-checked Boolean row identities used by the exact-2-in-4 Rust row
invariant.  The variable `m` denotes the value of an arbitrary shift monomial;
these identities are pointwise and therefore do not depend on a particular
bitmask encoding.
-/

def rowLin2 (m x₁ x₂ x₃ x₄ : Bool) : Bool :=
  (m && x₁) ^^ (m && x₂) ^^ (m && x₃) ^^ (m && x₄)

def rowLin1 (m x₁ x₂ x₃ x₄ : Bool) : Bool :=
  m ^^ (m && x₁) ^^ (m && x₂) ^^ (m && x₃) ^^ (m && x₄)

def rowQuad2 (m x₁ x₂ x₃ x₄ : Bool) : Bool :=
  m ^^ (m && x₁ && x₂) ^^ (m && x₁ && x₃) ^^ (m && x₁ && x₄) ^^
    (m && x₂ && x₃) ^^ (m && x₂ && x₄) ^^ (m && x₃ && x₄)

def rowQuad1 (m x₁ x₂ x₃ x₄ : Bool) : Bool :=
  (m && x₁ && x₂) ^^ (m && x₁ && x₃) ^^ (m && x₁ && x₄) ^^
    (m && x₂ && x₃) ^^ (m && x₂ && x₄) ^^ (m && x₃ && x₄)

def clauseLin2 (x₁ x₂ x₃ x₄ : Bool) : Bool :=
  x₁ ^^ x₂ ^^ x₃ ^^ x₄

def clauseLin1 (x₁ x₂ x₃ x₄ : Bool) : Bool :=
  true ^^ x₁ ^^ x₂ ^^ x₃ ^^ x₄

def clauseQuad2 (x₁ x₂ x₃ x₄ : Bool) : Bool :=
  true ^^ (x₁ && x₂) ^^ (x₁ && x₃) ^^ (x₁ && x₄) ^^
    (x₂ && x₃) ^^ (x₂ && x₄) ^^ (x₃ && x₄)

def clauseQuad1 (x₁ x₂ x₃ x₄ : Bool) : Bool :=
  (x₁ && x₂) ^^ (x₁ && x₃) ^^ (x₁ && x₄) ^^
    (x₂ && x₃) ^^ (x₂ && x₄) ^^ (x₃ && x₄)

theorem row_linear_two_is_shift_times_clause
    (m x₁ x₂ x₃ x₄ : Bool) :
    rowLin2 m x₁ x₂ x₃ x₄ = (m && clauseLin2 x₁ x₂ x₃ x₄) := by
  cases m <;> cases x₁ <;> cases x₂ <;> cases x₃ <;> cases x₄ <;> decide

theorem row_linear_one_is_shift_times_clause
    (m x₁ x₂ x₃ x₄ : Bool) :
    rowLin1 m x₁ x₂ x₃ x₄ = (m && clauseLin1 x₁ x₂ x₃ x₄) := by
  cases m <;> cases x₁ <;> cases x₂ <;> cases x₃ <;> cases x₄ <;> decide

theorem row_quadratic_two_is_shift_times_clause
    (m x₁ x₂ x₃ x₄ : Bool) :
    rowQuad2 m x₁ x₂ x₃ x₄ = (m && clauseQuad2 x₁ x₂ x₃ x₄) := by
  cases m <;> cases x₁ <;> cases x₂ <;> cases x₃ <;> cases x₄ <;> decide

theorem row_quadratic_one_is_shift_times_clause
    (m x₁ x₂ x₃ x₄ : Bool) :
    rowQuad1 m x₁ x₂ x₃ x₄ = (m && clauseQuad1 x₁ x₂ x₃ x₄) := by
  cases m <;> cases x₁ <;> cases x₂ <;> cases x₃ <;> cases x₄ <;> decide
