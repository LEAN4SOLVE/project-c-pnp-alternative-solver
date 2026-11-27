import Mathlib
abbrev Clause3 (n : ℕ) := (Fin 3 → Fin n) × (Fin 3 → Bool)
def Clause3.holds {n : ℕ} (c : Clause3 n) (a : Fin n → Bool) : Prop := ∃ k, a (c.1 k) = !(c.2 k)
instance {n : ℕ} (c : Clause3 n) (a : Fin n → Bool) : Decidable (c.holds a) := by
  unfold Clause3.holds; infer_instance
abbrev Formula3 (n m : ℕ) := Fin m → Clause3 n
def wtClause (j : Fin 22) : Clause3 45 :=
  if j.val = 0 then (![0, 1, 2], ![false, false, false])
  else (![(((j.val - 1) / 7 : ℕ) : Fin 45),
          ((3 + 14 * ((j.val - 1) / 7) + 2 * ((j.val - 1) % 7) : ℕ) : Fin 45),
          ((4 + 14 * ((j.val - 1) / 7) + 2 * ((j.val - 1) % 7) : ℕ) : Fin 45)],
        ![true, false, false])

def weightTrap : Formula3 45 22 := wtClause

theorem weightTrap_distinct_aux : ∀ j : Fin 22, ∀ k l : Fin 3, (weightTrap j).1 k = (weightTrap j).1 l → k = l := by
  decide
example : True := trivial
#exit
  have h : ∀ j : Fin 22, ∀ k l : Fin 3, (weightTrap j).1 k = (weightTrap j).1 l → k = l := by decide
  intro j k l hkl
  exact h j k l hkl

/-- [Sonnet] the all-false vertex violates exactly clause `0`. -/
theorem weightTrap_allFalse_holds :
    ¬ (weightTrap 0).holds (fun _ => false) ∧ ∀ m : Fin 22, m ≠ 0 → (weightTrap m).holds (fun _ => false) := by
  refine ⟨by decide, ?_⟩
  decide

/-- [Sonnet] the combinatorial core: from the all-false vertex, ANY set of at most three variables set true either leaves clause `0`
violated or violates at least five clauses. -/
theorem weightTrap_flip_cost : ∀ i j k : Fin 45,
    ¬ (weightTrap 0).holds (fun l => decide (l = i ∨ l = j ∨ l = k)) ∨
    5 ≤ (Finset.univ.filter fun m : Fin 22 =>
      ¬ (weightTrap m).holds (fun l => decide (l = i ∨ l = j ∨ l = k))).card := by
  decide +kernel
