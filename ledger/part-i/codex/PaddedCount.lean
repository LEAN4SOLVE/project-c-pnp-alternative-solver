import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace PaddedCount

/-- A disjoint strict clause admits seven of the eight assignments to its new bits. -/
theorem attach {A : Type} (models : Finset A) :
    (models.product ((Finset.univ : Finset (Fin 8)).erase 0)).card = 7 * models.card := by
  rw [Finset.product_eq_sprod, Finset.card_product]
  have h : ((Finset.univ : Finset (Fin 8)).erase 0).card = 7 := by decide
  rw [h, Nat.mul_comm]

/-- Normalize a density estimate by the number of padded assignments first.
    An error below one in the padded count recovers the unpadded count by rounding. -/
theorem extract (a : ℚ) (k : ℕ) (h : |a - 7*(k : ℚ)| < 1) :
    |a/7-(k : ℚ)| < 1/2 := by
  rw [abs_lt] at h ⊢
  constructor <;> linarith [h.1,h.2]

/-- Four clauses force z; two ternary clauses with opposite padding signs encode z → w.
    The product-law energy is below one even when the only currently violated
    clause omits w, which every solution needs to change. -/
def repairEnergy (z w u v t : ℚ) : ℚ :=
  (1-z)*((1-u)*(1-v)+(1-u)*v+u*(1-v)+u*v) + z*(1-w)*((1-t)+t)

theorem repair_energy (z w u v t : ℚ) : repairEnergy z w u v t = 1-z*w := by
  unfold repairEnergy
  ring

def repairClauses (z w u v t : Bool) : List Bool :=
  [z || u || v, z || u || !v, z || !u || v, z || !u || !v,
   !z || w || t, !z || w || !t]

theorem repair_model (z w u v t : Bool) :
    (repairClauses z w u v t).all id = (z && w) := by decide +revert

theorem repair_witness :
    repairEnergy (1/8) (1/8) 0 0 0 = 63/64 ∧
    repairClauses false false false false false = [false,true,true,true,true,true] ∧
    ∀ z u v t, (repairClauses z false u v t).all id = false := by
  refine ⟨by norm_num [repair_energy], rfl, fun z u v t => ?_⟩
  simp [repair_model]

theorem repair_polar_witness :
    repairEnergy (1/128) (1/128) 0 0 0 = 16383/16384 ∧
    (1-(63/64 : ℚ)^2) < 4/81 ∧ (59/100 : ℚ) < 63/64 := by
  norm_num [repair_energy]

theorem repair_every_positive_probability (q : ℚ) (hq : 0 < q) :
    repairEnergy q q 0 0 0 < 1 := by
  rw [repair_energy]
  nlinarith [mul_pos hq hq]

#print axioms PaddedCount.repair_polar_witness
#print axioms PaddedCount.repair_witness
#print axioms PaddedCount.attach
#print axioms PaddedCount.extract
end PaddedCount
