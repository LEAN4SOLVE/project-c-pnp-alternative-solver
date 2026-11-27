import Base

noncomputable section
open Classical

/-! ### no SIMULTANEOUS descent: arbitrary weights, and the decoder's own quantity -/

/-- [Fable] if the repaired clause is still violated — no `xⱼ` turned true — then it is the ONLY
    violated clause, whatever else the assignment does: a guard is satisfied by its negative literal
    `¬xⱼ` as soon as `xⱼ` is false, and turning guard variables true only satisfies more. -/
theorem capTrap_viol_of_no_repair (G : ℕ) (b : Fin (3 + 2 * (G + 1)) → Bool)
    (hb : ∀ j : Fin 3, b (capX G j) = false) :
    violSet (capTrap G) b = {0} := by
  apply Finset.ext
  intro q
  simp only [violSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h
    by_contra hne
    have h0 : (q : ℕ) ≠ 0 := fun hh => hne (Fin.ext hh)
    have hq := q.isLt
    have h3 : ((q : ℕ) - 1) % 3 < 3 := by omega
    refine h ⟨0, ?_⟩
    simp only [capTrap, h0, ite_false, Matrix.cons_val_zero]
    rw [hb ⟨((q : ℕ) - 1) % 3, by omega⟩]
    simp
  · intro h hcon
    subst h
    obtain ⟨k, hk⟩ := hcon
    rw [capTrap_zero] at hk
    fin_cases k <;> simp_all [hb 0, hb 1, hb 2]

/-- [Fable] EUREKA XXXI — NO SIMULTANEOUS DESCENT, AND NO CAP NEEDED.  At the all-false vertex of
    `capTrap G` with `G ≥ 3`, for EVERY weight vector with nonnegative weights — bounded or not — every
    at-most-three-flip move either fails to lower the weighted energy at all, or STRICTLY RAISES the
    unweighted energy.  No constraint on the weights at all is needed — not even nonnegativity — because
    the first branch is an EQUALITY of sums over identical violated sets.  The reason is structural rather than numerical: the only way to change the
    weighted energy is to change the violated SET, and from this vertex the violated set either stays
    exactly `{c₀}` (so the weighted energy is unchanged, whatever the weights) or grows to at least
    `G-1` clauses (so the unweighted energy rises).  Since the decoder threshold is on the UNWEIGHTED
    energy, a weighted method that never raises it can never move here. -/
theorem capTrap_no_simultaneous_descent (G : ℕ) (hG : 3 ≤ G)
    (a : Fin (1 + 3 * (G + 1)) → ℝ)
    (b : Fin (3 + 2 * (G + 1)) → Bool) (hcard : (trueSet b).card ≤ 3) :
    (capTrap G).toSystem.wEnergy a (spinOf (fun _ => false))
        ≤ (capTrap G).toSystem.wEnergy a (spinOf b)
      ∨ (capTrap G).toSystem.totalEnergy (spinOf (fun _ => false))
          < (capTrap G).toSystem.totalEnergy (spinOf b) := by
  classical
  by_cases hrep : ∃ j : Fin 3, b (capX G j) = true
  · obtain ⟨j, hj⟩ := hrep
    refine Or.inr ?_
    have hge := capTrap_viol_card_ge G b hcard j hj
    have h2 : 2 ≤ (violSet (capTrap G) b).card := by omega
    rw [totalEnergy_spinOf_eq_violCard, totalEnergy_spinOf_eq_violCard, capTrap_viol_allFalse]
    have : (2 : ℝ) ≤ ((violSet (capTrap G) b).card : ℝ) := by exact_mod_cast h2
    simp only [Finset.card_singleton, Nat.cast_one]
    linarith
  · refine Or.inl ?_
    push Not at hrep
    have hb : ∀ j : Fin 3, b (capX G j) = false := by
      intro j; simpa using hrep j
    rw [wEnergy_spinOf_eq_sum_viol, wEnergy_spinOf_eq_sum_viol,
      capTrap_viol_allFalse, capTrap_viol_of_no_repair G b hb]

/-- [Fable] assignments differing in at most `k` coordinates. -/
def hammingLe {n : ℕ} (b b' : Fin n → Bool) (k : ℕ) : Prop :=
  (Finset.univ.filter fun i => b i ≠ b' i).card ≤ k

theorem hammingLe_allFalse_iff {n k : ℕ} (b' : Fin n → Bool) :
    hammingLe (fun _ => false) b' k ↔ (trueSet b').card ≤ k := by
  unfold hammingLe trueSet
  congr! 2
  apply Finset.filter_congr
  intro i _
  cases b' i <;> simp

/-- [Fable] the simultaneous form of the Keystone, with the weights entirely free: at every Boolean
    vertex of energy at least one — so, not decodable — there should be SOME weighting (nonnegative or
    not) and some move of at most three coordinates that gains `c` in the weighted energy WITHOUT raising the
    unweighted energy that the decoder actually reads. -/
def SimultaneousEscape (c : ℝ) : Prop :=
  ∀ (n m : ℕ) (F : Formula3 n m) (b : Fin n → Bool), F.satisfiable →
    1 ≤ F.toSystem.totalEnergy (spinOf b) →
      ∃ (a : Fin m → ℝ),
        ∃ b' : Fin n → Bool, hammingLe b b' 3 ∧
          F.toSystem.wEnergy a (spinOf b') ≤ F.toSystem.wEnergy a (spinOf b) - c ∧
          F.toSystem.totalEnergy (spinOf b') ≤ F.toSystem.totalEnergy (spinOf b)

/-- [Fable] EUREKA XXXII — THE SIMULTANEOUS KEYSTONE IS FALSE, for every `c > 0` and with NO cap on the
    weights.  This closes the weighted axis completely: §107 killed every bounded cap, §107 showed an
    unbounded cap descends only by raising the unweighted energy, and this says the two cannot be had at
    once.  What is NOT refuted, and is the only thing left of the programme, is a method that allows the
    unweighted energy to RISE and bets on a later descent; such a method has no certificate from the
    decoder threshold, which is a statement about sublevel sets of the unweighted energy alone. -/
theorem simultaneousEscape_false (c : ℝ) (hc : 0 < c) : ¬ SimultaneousEscape c := by
  intro H
  classical
  have hE : 1 ≤ (capTrap 3).toSystem.totalEnergy (spinOf (fun _ => false)) := by
    rw [totalEnergy_spinOf_eq_violCard, capTrap_viol_allFalse]; simp
  obtain ⟨a, b', hham, hdrop, hrise⟩ :=
    H (3 + 2 * (3 + 1)) (1 + 3 * (3 + 1)) (capTrap 3) (fun _ => false) (capTrap_satisfiable 3) hE
  have hcard3 : (trueSet b').card ≤ 3 := (hammingLe_allFalse_iff b').1 hham
  rcases capTrap_no_simultaneous_descent 3 (le_refl 3) a b' hcard3 with h | h
  · linarith
  · linarith

/-! ### a counting matter closed in passing (ASI B-124) -/

/-- [Fable] ASI B-124, exactly: the number of coefficient slots of a dense affine reconstruction over
    `N` variables — one constant, `N` linear and `N.choose 2` quadratic — is `(N² + N + 2)/2`, written
    without division as `2·(1 + N + N.choose 2) = N² + N + 2`.  Quadratic in `N` for every `N`. -/
theorem affine_slot_count (N : ℕ) : 2 * (1 + N + N.choose 2) = N ^ 2 + N + 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      ring_nf
      ring_nf at ih
      omega

end
