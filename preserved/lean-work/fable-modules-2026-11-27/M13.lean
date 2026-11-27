import M12

noncomputable section
open Classical

/-! ### F.  the trap in its GENERAL form, and the ALL-`N` family of unbounded depth -/

/-- [Fable] the `flipTrap` obstruction in its general form: whatever three-element (or smaller) set of
    coordinates is released from the all-false vertex, and whatever box values are put there, the energy
    stays at least `1`.  This is the §93 boundary witness freed of the `update`-triple shape. -/
theorem flipTrap_trap_general (T : Finset (Fin 8)) (hT : T.card ≤ 3) (y : Fin 8 → ℝ)
    (hyB : ∀ l, InBox (y l)) (hoff : ∀ l, l ∉ T → y l = -1) :
    1 ≤ flipTrap.toSystem.totalEnergy y := by
  classical
  rw [← wEnergy_one]
  refine wEnergy_ge_of_vertices flipTrap.toSystem
    (flipTrap.toSystem_distinct flipTrap_distinct) (fun _ => 1) 1 T y hyB
    (fun l hl => Or.inr (hoff l hl)) (fun z hzv hzi => ?_)
  set b : Fin 8 → Bool := fun l => decide (z l = 1) with hb
  have hzspin : z = spinOf b := by
    funext l
    rcases hzv l with h | h
    · simp [spinOf, hb, h]
    · have hne : ¬ (z l = (1 : ℝ)) := by rw [h]; norm_num
      simp [spinOf, hb, h]
  have hsub : trueSet b ⊆ T := by
    intro l hl
    have hz1 : z l = 1 := by
      have hbt : b l = true := by simpa [trueSet] using hl
      simpa [hb] using hbt
    by_contra hcon
    have hm1 : z l = -1 := by rw [hzi l hcon]; exact hoff l hcon
    rw [hz1] at hm1; norm_num at hm1
  have hcard : (trueSet b).card ≤ 3 := le_trans (Finset.card_le_card hsub) hT
  have hnotsat : ¬ flipTrap.satBy b := by
    intro hsat
    have h4 := flipTrap_solutions_far b hsat
    omega
  rw [wEnergy_one, hzspin]
  exact one_le_totalEnergy_spinOf_of_not_satBy flipTrap hnotsat

/-- [Fable] `k` disjoint copies of the boundary witness: `8k` variables, `9k` clauses. -/
def trapCopies (k : ℕ) : GenClauseSystem (Fin k × Fin 8) (Fin k × Fin 9) :=
  flipTrap.toSystem.toGen.copies k

theorem trapCopies_satisfiable (k : ℕ) :
    ∃ x : Fin k × Fin 8 → ℝ, (∀ z, x z = 1 ∨ x z = -1) ∧ (trapCopies k).totalEnergy x = 0 := by
  obtain ⟨a, hsat⟩ := flipTrap_satisfiable
  refine ⟨fun z => spinOf a z.2, fun z => ?_, ?_⟩
  · rcases spinOf_isBoolVertex a z.2 with h | h
    · exact Or.inl h
    · exact Or.inr h
  · have h0 : flipTrap.toSystem.totalEnergy (spinOf a) = 0 :=
      (claim019_core_zero_energy_iff_all_clauses_sat flipTrap.toSystem
        flipTrap.toSystem_wellFormed (spinOf_isBoolVertex a)).2
        fun j => (flipTrap.clauseSat_spinOf_iff a j).2 (hsat j)
    unfold trapCopies
    rw [GenClauseSystem.copies_totalEnergy]
    simp [ClauseSystem.toGen_totalEnergy, h0]

theorem trapCopies_vertex_energy (k : ℕ) :
    (trapCopies k).totalEnergy (fun _ => (-1:ℝ)) = k := by
  unfold trapCopies
  rw [GenClauseSystem.copies_totalEnergy]
  have h : ∀ j : Fin k, flipTrap.toSystem.toGen.totalEnergy (fun i => (-1:ℝ)) = 1 := by
    intro _; rw [ClauseSystem.toGen_totalEnergy]; exact flipTrap_allFalse_energy
  rw [Finset.sum_congr rfl fun j _ => h j]
  simp

/-- [Fable] EUREKA XX — AN ALL-`k` FAMILY OF UNBOUNDED DEPTH.  For every `k` the `k`-fold copy of the
    boundary witness is a satisfiable 3-CNF on `8k` variables and `9k` clauses whose all-false vertex
    carries energy exactly `k`, and NO `≤ 3`-coordinate box move from that vertex lowers the energy at
    all.  So the gap between the trapped value and the optimum `0` is unbounded, and the `{1,2,3}`-sparse
    boundary failure of §93 is not a small-instance artefact: it scales linearly in the instance size. -/
theorem trapCopies_trapped (k : ℕ) (p q r : Fin k × Fin 8) {a b c : ℝ}
    (ha : InBox a) (hb : InBox b) (hc : InBox c) :
    (trapCopies k).totalEnergy (fun _ => (-1:ℝ))
      ≤ (trapCopies k).totalEnergy
          (Function.update (Function.update (Function.update (fun _ => (-1:ℝ)) p a) q b) r c) := by
  classical
  set Y : Fin k × Fin 8 → ℝ :=
    Function.update (Function.update (Function.update (fun _ => (-1:ℝ)) p a) q b) r c with hY
  have hYbox : ∀ z, InBox (Y z) := by
    intro z
    by_cases h3 : z = r
    · subst h3; simpa [hY] using hc
    · rw [hY, Function.update_of_ne h3]
      by_cases h2 : z = q
      · subst h2; simpa using hb
      · rw [Function.update_of_ne h2]
        by_cases h1 : z = p
        · subst h1; simpa using ha
        · rw [Function.update_of_ne h1]; exact ⟨by norm_num, by norm_num⟩
  have hYoff : ∀ z, z ≠ p → z ≠ q → z ≠ r → Y z = -1 := by
    intro z h1 h2 h3
    rw [hY, Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1]
  set T : Finset (Fin 8) := ({p, q, r} : Finset (Fin k × Fin 8)).image Prod.snd with hT
  have hTcard : T.card ≤ 3 := by
    refine le_trans Finset.card_image_le ?_
    refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
    exact le_trans (Finset.card_insert_le _ _) (by simp)
  have hper : ∀ j : Fin k, (1:ℝ) ≤ flipTrap.toSystem.totalEnergy (fun i => Y (j, i)) := by
    intro j
    refine flipTrap_trap_general T hTcard _ (fun i => hYbox (j, i)) (fun i hi => ?_)
    have hnp : (j, i) ≠ p := by
      intro h; exact hi (by rw [hT]; exact Finset.mem_image.2 ⟨p, by simp, by rw [← h]⟩)
    have hnq : (j, i) ≠ q := by
      intro h; exact hi (by rw [hT]; exact Finset.mem_image.2 ⟨q, by simp, by rw [← h]⟩)
    have hnr : (j, i) ≠ r := by
      intro h; exact hi (by rw [hT]; exact Finset.mem_image.2 ⟨r, by simp, by rw [← h]⟩)
    exact hYoff (j, i) hnp hnq hnr
  rw [trapCopies_vertex_energy]
  unfold trapCopies
  rw [GenClauseSystem.copies_totalEnergy]
  calc (k : ℝ) = ∑ _j : Fin k, (1:ℝ) := by simp
    _ ≤ ∑ j : Fin k, flipTrap.toSystem.toGen.totalEnergy (fun i => Y (j, i)) :=
        Finset.sum_le_sum fun j _ => by rw [ClauseSystem.toGen_totalEnergy]; exact hper j

end
