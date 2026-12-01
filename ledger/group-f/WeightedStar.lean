import Mathlib.Tactic

/-! A dual certificate for the clause-scope common-guard star. Small positive
tie-breaking perturbations leave its fractional optimum exactly where it was. -/
namespace GroupFPerturb
variable {ι : Type*} [Fintype ι]

theorem price_identity (c x : ι → ℝ) (w d priceLevel : ℝ)
    (balance : ∑ i, (priceLevel - c i) = d) :
    (∑ i, c i * x i) + d*w =
      priceLevel * (∑ i, x i) + ∑ i, (priceLevel-c i)*(w-x i) := by
  rw [← balance,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; ring

theorem unique (c x : ι → ℝ) (w d priceLevel : ℝ)
    (balance : ∑ i, (priceLevel-c i) = d) (pos : 0 < priceLevel) (spread : ∀ i, c i < priceLevel)
    (cover : 1 ≤ ∑ i, x i) (guard : ∀ i, x i ≤ w)
    (price : (∑ i, c i*x i)+d*w ≤ priceLevel) :
    (∀ i, x i = w) ∧ (Fintype.card ι : ℝ)*w = 1 := by
  rw [price_identity c x w d priceLevel balance] at price
  have nonnegative (i : ι) : 0 ≤ (priceLevel-c i)*(w-x i) :=
    mul_nonneg (sub_nonneg.mpr (spread i).le) (sub_nonneg.mpr (guard i))
  have extra := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => nonnegative i)
  have mins : priceLevel ≤ priceLevel * ∑ i, x i := by simpa using mul_le_mul_of_nonneg_left cover pos.le
  have zero : ∑ i, (priceLevel-c i)*(w-x i) = 0 := by linarith
  have hit (i : ι) : x i=w := by
    have each := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nonnegative j)).1 zero i (Finset.mem_univ i)
    rcases mul_eq_zero.mp each with h | h
    · linarith [spread i]
    · linarith
  refine ⟨hit,?_⟩
  have total : ∑ i, x i = 1 := by nlinarith
  simpa [hit] using total

theorem stated_perturbation :
    let ε := (1:ℝ)/2^20
    let d := 1+4*ε
    let c : Fin 3 → ℝ := ![1+ε,1+2*ε,1+3*ε]
    let priceLevel := (d+∑ i, c i)/3
    (∑ i, (priceLevel-c i) = d) ∧ 0 < priceLevel ∧ ∀ i, c i < priceLevel := by
  dsimp
  simp only [Fin.sum_univ_three]
  refine ⟨by norm_num,by norm_num,?_⟩
  intro i; fin_cases i <;> norm_num

#print axioms unique
#print axioms stated_perturbation
end GroupFPerturb
