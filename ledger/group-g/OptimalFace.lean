import Geometry
namespace GroupG.Geometry

/-- For finite affine LP rows and a fixed feasible corner, stripping a
strictly positive mass is possible exactly when every tight row at the
current point is also tight at the corner. Slack arrays include all rows. -/
theorem positive_strip_iff_active {ι : Type*} [Fintype ι] (mid atom : ι → ℝ)
    (hm : ∀ i, 0 ≤ mid i) (hs : ∀ i, 0 ≤ atom i) :
    (∃ a : ℝ, 0<a ∧ a<1 ∧ ∀ i, 0 ≤ (mid i-a*atom i)/(1-a)) ↔
    ∀ i, mid i=0 → atom i=0 := by
  classical
  constructor
  · rintro ⟨a,ha,hb,strip⟩ i hi
    have h := ((strip_iff mid atom a hb).mp strip) i
    by_contra hn
    have pos := mul_pos ha (lt_of_le_of_ne (hs i) (Ne.symm hn))
    linarith
  · intro active
    have uniform (s : Finset ι) : ∃ a : ℝ, 0<a ∧ a<1 ∧ ∀ i∈s, a*atom i ≤ mid i := by
      induction s using Finset.induction_on with
      | empty => exact ⟨1/2,by norm_num,by norm_num,by simp⟩
      | @insert i s _ ih =>
        obtain ⟨a,ha,hb,rest⟩ := ih
        by_cases hz : atom i=0
        · refine ⟨a,ha,hb,?_⟩
          intro j hj; rcases Finset.mem_insert.mp hj with rfl|hj
          · simpa [hz] using hm j
          · exact rest j hj
        · have hp := lt_of_le_of_ne (hs i) (Ne.symm hz)
          have pm : 0 < mid i := lt_of_le_of_ne (hm i) (Ne.symm (fun h => hz (active i h)))
          let b := min a (mid i / atom i)
          have ba : b ≤ a := min_le_left ..
          refine ⟨b,lt_min ha (div_pos pm hp),lt_of_le_of_lt ba hb,?_⟩
          intro j hj; rcases Finset.mem_insert.mp hj with rfl|hj
          · exact (le_div_iff₀ hp).mp (min_le_right ..)
          · exact (mul_le_mul_of_nonneg_right ba (hs j)).trans (rest j hj)
    obtain ⟨a,ha,hb,all⟩ := uniform Finset.univ
    exact ⟨a,ha,hb,(strip_iff mid atom a hb).mpr (fun i => all i (Finset.mem_univ i))⟩
end GroupG.Geometry
