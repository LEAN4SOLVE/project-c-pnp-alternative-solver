import Base

noncomputable section
open Classical

/-! ### what a descent certificate may NOT be: any functional of the clause energies -/

/-- [Fable] at a spin vertex the clause-energy vector is the indicator of the violated set, so two
    vertices with the SAME violated set carry literally the same clause energies. -/
theorem clauseEnergy_spinOf_congr_of_violSet {n m : ℕ} (F : Formula3 n m) {b b' : Fin n → Bool}
    (h : violSet F b = violSet F b') :
    (fun j => F.toSystem.clauseEnergy (spinOf b) j)
      = fun j => F.toSystem.clauseEnergy (spinOf b') j := by
  funext j
  rw [clauseEnergy_spinOf_eq_ite, clauseEnergy_spinOf_eq_ite]
  have hmem := Finset.ext_iff.mp h j
  have hj : (¬ (F j).holds b) ↔ (¬ (F j).holds b') := by simpa [violSet] using hmem
  have hiff : (F j).holds b ↔ (F j).holds b' := not_iff_not.mp hj
  by_cases hb : (F j).holds b
  · simp [hb, hiff.mp hb]
  · have hb' : ¬ (F j).holds b' := fun hh => hb (hiff.mpr hh)
    simp [hb, hb']

/-- [Fable] EUREKA XXXIII — NO FUNCTIONAL OF THE CLAUSE ENERGIES CAN CERTIFY DESCENT.  Let `Φ` be ANY
    function of the clause-energy vector whatever — the total energy, any weighted sum, a soft-max or
    `log_b`-sum-exponential potential with any base `b` and any scaling, any `p`-norm, anything at all,
    linear or not.  At the all-false vertex of `capTrap G` with `G ≥ 3`, every at-most-three-flip move
    either leaves `Φ` EXACTLY unchanged, or strictly raises the unweighted energy.  The reason is that at
    a vertex the clause energies are the indicator of the violated set, and from this vertex that set
    either stays identical — so every such `Φ` is literally constant along the move — or grows, so the
    unweighted energy rises.  This subsumes §108 (the weighted case is the linear `Φ`) and answers the
    question of what the next object can be: a monotone quantity for a path on which the unweighted energy
    may rise CANNOT factor through the clause energies.  It has to read the geometry of the point. -/
theorem capTrap_no_clause_energy_certificate (G : ℕ) (hG : 3 ≤ G)
    (Φ : (Fin (1 + 3 * (G + 1)) → ℝ) → ℝ)
    (b : Fin (3 + 2 * (G + 1)) → Bool) (hcard : (trueSet b).card ≤ 3) :
    Φ (fun j => (capTrap G).toSystem.clauseEnergy (spinOf b) j)
        = Φ (fun j => (capTrap G).toSystem.clauseEnergy (spinOf (fun _ => false)) j)
      ∨ (capTrap G).toSystem.totalEnergy (spinOf (fun _ => false))
          < (capTrap G).toSystem.totalEnergy (spinOf b) := by
  classical
  by_cases hrep : ∃ j : Fin 3, b (capX G j) = true
  · obtain ⟨j, hj⟩ := hrep
    refine Or.inr ?_
    have hge := capTrap_viol_card_ge G b hcard j hj
    have h2 : 2 ≤ (violSet (capTrap G) b).card := by omega
    rw [totalEnergy_spinOf_eq_violCard, totalEnergy_spinOf_eq_violCard, capTrap_viol_allFalse]
    have hc : (2 : ℝ) ≤ ((violSet (capTrap G) b).card : ℝ) := by exact_mod_cast h2
    simp only [Finset.card_singleton, Nat.cast_one]
    linarith
  · refine Or.inl ?_
    push Not at hrep
    have hb : ∀ j : Fin 3, b (capX G j) = false := fun j => by simpa using hrep j
    have hsets : violSet (capTrap G) b = violSet (capTrap G) (fun _ => false) := by
      rw [capTrap_viol_of_no_repair G b hb, capTrap_viol_allFalse]
    rw [clauseEnergy_spinOf_congr_of_violSet (capTrap G) hsets]

/-- [Fable] the same statement in the form the programme actually needs: for every `Φ` there is a
    satisfiable instance and a non-decodable vertex at which no at-most-three-flip move both decreases
    `Φ` and does not raise the unweighted energy. -/
theorem no_clause_energy_certificate_exists
    (Φ : ∀ m : ℕ, (Fin m → ℝ) → ℝ) :
    ∃ (n m : ℕ) (F : Formula3 n m) (b : Fin n → Bool), F.satisfiable ∧
      1 ≤ F.toSystem.totalEnergy (spinOf b) ∧
      ∀ b' : Fin n → Bool, hammingLe b b' 3 →
        F.toSystem.totalEnergy (spinOf b') ≤ F.toSystem.totalEnergy (spinOf b) →
          Φ m (fun j => F.toSystem.clauseEnergy (spinOf b') j)
            = Φ m (fun j => F.toSystem.clauseEnergy (spinOf b) j) := by
  refine ⟨3 + 2 * (3 + 1), 1 + 3 * (3 + 1), capTrap 3, (fun _ => false), capTrap_satisfiable 3, ?_,
    fun b' hham hnorise => ?_⟩
  · rw [totalEnergy_spinOf_eq_violCard, capTrap_viol_allFalse]; simp
  · have hcard : (trueSet b').card ≤ 3 := (hammingLe_allFalse_iff b').1 hham
    rcases capTrap_no_clause_energy_certificate 3 (le_refl 3) (Φ (1 + 3 * (3 + 1))) b' hcard with h | h
    · exact h
    · exact absurd hnorise (by linarith)

end
