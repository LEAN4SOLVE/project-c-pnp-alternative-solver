import Mathlib.Tactic
namespace GroupG.SparseSigns

/-- For a fixed list of strict clause supports, each assignment forbids
exactly one of eight sign patterns at each position. The supports need
not be distinct, random or independent in this counting argument. -/
abbrev SatisfyingSignings (n m : Nat) (bad : (Fin n → Bool) → Fin m → Fin 8) :=
  {s : Fin m → Fin 8 // ∃ x, ∀ i, s i ≠ bad x i}
abbrev Marked (n m : Nat) (bad : (Fin n → Bool) → Fin m → Fin 8) :=
  (x : Fin n → Bool) × ((i : Fin m) → {t : Fin 8 // t ≠ bad x i})

theorem signings_bound (n m : Nat) (bad : (Fin n → Bool) → Fin m → Fin 8) :
    Nat.card (SatisfyingSignings n m bad) ≤ 2^n*7^m := by
  classical
  let enc (s : SatisfyingSignings n m bad) : Marked n m bad :=
    ⟨s.property.choose,fun i => ⟨s.val i,s.property.choose_spec i⟩⟩
  let read (p : Marked n m bad) (i : Fin m) := (p.2 i).val
  have inj : Function.Injective enc := by
    intro a b eqn
    exact Subtype.ext (congrArg read eqn)
  have card7 (v : Fin 8) : Fintype.card {t : Fin 8 // t ≠ v} = 7 := by
    simp
  have mc : Nat.card (Marked n m bad) = 2^n*7^m := by
    rw [Nat.card_eq_fintype_card]
    simp [Marked,Fintype.card_sigma,Fintype.card_pi,card7]
  rw [←mc]
  exact Nat.card_le_card_of_injective enc inj

theorem density_six (n : Nat) :
    (2:ℚ)^n*(7/8)^(6*n) = (117649/131072 : ℚ)^n := by
  rw [pow_mul,←mul_pow]; norm_num
theorem rate_below_one : (0:ℚ)<117649/131072 ∧ (117649:ℚ)/131072<1 := by norm_num
end GroupG.SparseSigns
