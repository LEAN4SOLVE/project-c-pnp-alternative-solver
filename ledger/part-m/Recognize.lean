import PartM

namespace PartM.Recognize
variable {α : Type*} [DecidableEq α]

def omissions (r : Finset α) := r.image (fun x => r.erase x)

def hits (cs : Finset (Finset α)) (a : α) := cs.filter fun c => a ∈ c

/-- A single unaffected signed literal suffices to reconstruct its whole row. -/
theorem union_hits (r : Finset α) (a : α) (ha : a ∈ r) (hr : 3 ≤ r.card) :
    (hits (omissions r) a).biUnion id = r := by
  ext x
  constructor
  · intro hx
    obtain ⟨c,hc,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc).1
    exact Finset.mem_of_mem_erase hx
  · intro hx
    have outside : ∃ j ∈ r, j ≠ a ∧ j ≠ x := by
      by_contra! h
      have small : r ⊆ ({a,x} : Finset α) := by
        intro j hj
        by_cases same : j=a
        · simp [same]
        · simp [h j hj same]
      have bound := (Finset.card_le_card small).trans (Finset.card_insert_le a {x})
      simp at bound; omega
    obtain ⟨j,hj,ja,jx⟩ := outside
    exact Finset.mem_biUnion.mpr ⟨r.erase j, Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨j,hj,rfl⟩,Finset.mem_erase.mpr ⟨ja.symm,ha⟩⟩,
      Finset.mem_erase.mpr ⟨jx.symm,hx⟩⟩

/-- The two genuine histograms are two binary clauses or three ternary clauses.
Extra ternary clauses always leave a detectable trace on their signed literals. -/
def normal (binary ternary : ℕ) : Prop := (binary = 2 ∧ ternary = 0) ∨ (binary = 0 ∧ ternary = 3)

theorem clean_iff (b t r : ℕ) (h : normal b t) : normal b (t+r) ↔ r = 0 := by
  unfold normal at *; omega

/-- Every residual clause from a missed row touches only marked signed literals.
Any single unmarked member would have reconstructed that row. -/
theorem missed_subset (marks row : Finset α) (found : Prop)
    (recover : ∀ i ∈ row, i ∉ marks → found) (miss : ¬found) : row ⊆ marks := by
  classical
  intro i hi
  by_contra hn
  exact miss (recover i hi hn)

theorem marked_width {ι : Type*} [Fintype ι] (extra : ι → Finset α)
    (bound : ∀ i, (extra i).card ≤ 3) :
    (Finset.univ.biUnion extra).card ≤ 3 * Fintype.card ι := by
  calc
    _ ≤ ∑ i, (extra i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : ι, 3 := Finset.sum_le_sum (fun i _ => bound i)
    _ = _ := by simp [Nat.mul_comm]

#print axioms union_hits
#print axioms marked_width
end PartM.Recognize
