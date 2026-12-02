import D13Bounds
import SparseSigns
namespace D13
private theorem compatible (x : ℝ) (a : Bool) (h : ¬(x≠0 ∧ a≠decide (0≤x))) : 0≤sign a*x := by
  by_cases hx : x=0
  · simp [hx]
  · have ha : a=decide (0≤x) := by by_contra bad; exact h ⟨hx,bad⟩
    exact ha ▸ align x

theorem biased_clause_satisfied (x y z : ℝ) (a b c : Bool) (A B C D : ℝ)
    (bias : x≠0 ∨ y≠0 ∨ z≠0)
    (zero : (1+sign a*x)*(1+sign b*y)*(1+sign c*z)+A+B+C+D=0)
    (hA : |A|≤1/4) (hB : |B|≤1/4) (hC : |C|≤1/4) (hD : |D|≤1/4) :
    (x≠0 ∧ a≠decide (0≤x)) ∨ (y≠0 ∧ b≠decide (0≤y)) ∨ (z≠0 ∧ c≠decide (0≤z)) := by
  by_contra! no
  have ax := compatible x a (fun h => h.2 (no.1 h.1))
  have ay := compatible y b (fun h => h.2 (no.2.1 h.1))
  have az := compatible z c (fun h => h.2 (no.2.2 h.1))
  obtain ⟨ex,ey,ez,_⟩ := critical_zero_means _ _ _ _ _ _ _ ax ay az zero hA hB hC hD
  have nz (v : Bool) : sign v≠0 := by cases v <;> norm_num [sign]
  rcases bias with h|h|h
  · exact h ((mul_eq_zero.mp ex).resolve_left (nz a))
  · exact h ((mul_eq_zero.mp ey).resolve_left (nz b))
  · exact h ((mul_eq_zero.mp ez).resolve_left (nz c))

theorem exists_unsat (n m : Nat) (bad : (Fin n → Bool) → Fin m → Fin 8) (h : 2^n*7^m<8^m) :
    ∃ s : Fin m → Fin 8, ∀ x, ∃ i, s i=bad x i := by
  classical
  by_contra! allsat
  let enc (s : Fin m → Fin 8) : GroupG.SparseSigns.SatisfyingSignings n m bad := ⟨s,allsat s⟩
  have inj : Function.Injective enc := by intro a b h; exact congrArg Subtype.val h
  have le := (Nat.card_le_card_of_injective enc inj).trans (GroupG.SparseSigns.signings_bound n m bad)
  simp [Nat.card_eq_fintype_card] at le
  omega
theorem latin_density (bad : (Fin 48 → Bool) → Fin 256 → Fin 8) :
    ∃ s : Fin 256 → Fin 8, ∀ x, ∃ i, s i=bad x i := exists_unsat 48 256 bad (by decide +kernel)
end D13
