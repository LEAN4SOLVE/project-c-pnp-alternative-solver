import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

noncomputable section
open MvPolynomial

theorem groupBA_thm1_weight14_gf2_characterization
    (x₁ x₂ x₃ x₄ : Bool) :
    let w : ℕ := (if x₁ then 1 else 0) + (if x₂ then 1 else 0) +
      (if x₃ then 1 else 0) + (if x₄ then 1 else 0)
    let e1 := x₁ ^^ x₂ ^^ x₃ ^^ x₄
    let e2 := (x₁ && x₂) ^^ (x₁ && x₃) ^^ (x₁ && x₄) ^^
      (x₂ && x₃) ^^ (x₂ && x₄) ^^ (x₃ && x₄)
    let e4 := x₁ && x₂ && x₃ && x₄
    (w = 1 ∨ w = 4) ↔ (e2 = false ∧ (true ^^ e1 ^^ e4) = false) := by
  cases x₁ <;> cases x₂ <;> cases x₃ <;> cases x₄ <;> decide

def globalPhiValBA {n : ℕ} (p : Fin n × Fin 7) : MvPolynomial (Fin n) (ZMod 2) :=
  if p.2.val == 3 || p.2.val == 5 || p.2.val == 6 then
    1 + X p.1
  else X p.1

def globalPhiBA {n : ℕ} :
    MvPolynomial (Fin n × Fin 7) (ZMod 2) →ₐ[ZMod 2]
      MvPolynomial (Fin n) (ZMod 2) :=
  aeval globalPhiValBA

lemma globalPhiBA_terminal {n : ℕ} (v : Fin n) (j : Fin 3) :
    globalPhiBA (X (v, ⟨j.val, by omega⟩)) = X v := by
  unfold globalPhiBA
  rw [aeval_X]
  unfold globalPhiValBA
  fin_cases j <;> rfl

def naePolyBA {α : Type*} (u v w : α) : MvPolynomial α (ZMod 2) :=
  1 + X u + X v + X w + X u * X v + X v * X w + X u * X w

theorem groupBA_thm2_globalPhi_source_clause
    {n k : ℕ} (T : Fin k → Fin 3 → Fin n)
    (occTerm : Fin k → Fin 3 → Fin 3) (t : Fin k) :
    globalPhiBA (naePolyBA
      (T t 0, ⟨(occTerm t 0).val, by omega⟩)
      (T t 1, ⟨(occTerm t 1).val, by omega⟩)
      (T t 2, ⟨(occTerm t 2).val, by omega⟩)) =
    naePolyBA (T t 0) (T t 1) (T t 2) := by
  unfold naePolyBA
  simp only [map_add, map_mul, map_one, globalPhiBA_terminal]
