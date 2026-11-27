import Base

noncomputable section
open Classical

/-! ### the weighted energy at a spin vertex is the TOTAL WEIGHT OF THE VIOLATED CLAUSES -/

/-- [Fable] the clauses a Boolean assignment violates. -/
def violSet {n m : ℕ} (F : Formula3 n m) (b : Fin n → Bool) : Finset (Fin m) :=
  Finset.univ.filter fun j => ¬ (F j).holds b

/-- [Fable] the exact bookkeeping identity: at a spin vertex the weighted energy is the sum of the
    weights of the violated clauses, and nothing else. -/
theorem wEnergy_spinOf_eq_sum_viol {n m : ℕ} (F : Formula3 n m) (a : Fin m → ℝ) (b : Fin n → Bool) :
    F.toSystem.wEnergy a (spinOf b) = ∑ j ∈ violSet F b, a j := by
  unfold ClauseSystem.wEnergy violSet
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [clauseEnergy_spinOf_eq_ite]
  by_cases h : (F j).holds b <;> simp [h]

theorem violCard_le_wEnergy {n m : ℕ} (F : Formula3 n m) {a : Fin m → ℝ} (ha : ∀ j, 1 ≤ a j)
    (b : Fin n → Bool) : ((violSet F b).card : ℝ) ≤ F.toSystem.wEnergy a (spinOf b) := by
  rw [wEnergy_spinOf_eq_sum_viol]
  calc ((violSet F b).card : ℝ) = ∑ _j ∈ violSet F b, (1:ℝ) := by simp
    _ ≤ ∑ j ∈ violSet F b, a j := Finset.sum_le_sum fun j _ => ha j

theorem wEnergy_le_cap_mul_violCard {n m : ℕ} (F : Formula3 n m) {a : Fin m → ℝ} {B : ℝ}
    (ha : ∀ j, a j ≤ B) (b : Fin n → Bool) :
    F.toSystem.wEnergy a (spinOf b) ≤ B * (violSet F b).card := by
  rw [wEnergy_spinOf_eq_sum_viol]
  calc ∑ j ∈ violSet F b, a j ≤ ∑ _j ∈ violSet F b, B := Finset.sum_le_sum fun j _ => ha j
    _ = B * (violSet F b).card := by simp [Finset.sum_const, mul_comm]

theorem spinOf_const_false {n : ℕ} : spinOf (fun _ : Fin n => false) = fun _ => (-1 : ℝ) := by
  funext i; simp [spinOf]

/-! ### THE CAP TRAP: for every weight cap `B` a satisfiable instance whose vertex no bounded-weight
     sparse move can leave.  `3 + 2(G+1)` variables, `1 + 3(G+1)` clauses. -/

/-- [Fable] the three variables of the one clause violated at the all-false vertex. -/
def capX (G : ℕ) (j : Fin 3) : Fin (3 + 2 * (G + 1)) := ⟨j, by have := j.isLt; omega⟩

/-- [Fable] the first guard variable of guard `i`. -/
def capA (G : ℕ) (i : Fin (G + 1)) : Fin (3 + 2 * (G + 1)) := ⟨3 + 2 * i, by have := i.isLt; omega⟩

/-- [Fable] the second guard variable of guard `i`. -/
def capB (G : ℕ) (i : Fin (G + 1)) : Fin (3 + 2 * (G + 1)) := ⟨4 + 2 * i, by have := i.isLt; omega⟩

/-- [Fable] the clause index of the guard `(j, i)`. -/
def capGuard (G : ℕ) (j : Fin 3) (i : Fin (G + 1)) : Fin (1 + 3 * (G + 1)) :=
  ⟨1 + 3 * i + j, by have := i.isLt; have := j.isLt; omega⟩

/-- [Fable] one positive clause `x₀ ∨ x₁ ∨ x₂`, and for each `j` and each `i` a guard
    `¬xⱼ ∨ aᵢ ∨ bᵢ` on a private pair of fresh variables.  At the all-false vertex only the first
    clause is violated; repairing it turns some `xⱼ` true and breaks all `G+1` of its guards except
    those rescued by the at most two remaining flips. -/
def capTrap (G : ℕ) : Formula3 (3 + 2 * (G + 1)) (1 + 3 * (G + 1)) := fun m =>
  have hm : (m : ℕ) < 1 + 3 * (G + 1) := m.isLt
  if (m : ℕ) = 0 then (![capX G 0, capX G 1, capX G 2], ![false, false, false])
  else
    (![capX G ⟨((m : ℕ) - 1) % 3, by omega⟩,
       capA G ⟨((m : ℕ) - 1) / 3, by omega⟩,
       capB G ⟨((m : ℕ) - 1) / 3, by omega⟩], ![true, false, false])

theorem capTrap_zero (G : ℕ) :
    capTrap G 0 = (![capX G 0, capX G 1, capX G 2], ![false, false, false]) := by
  simp [capTrap]

theorem capTrap_guard (G : ℕ) (j : Fin 3) (i : Fin (G + 1)) :
    capTrap G (capGuard G j i) = (![capX G j, capA G i, capB G i], ![true, false, false]) := by
  have hj := j.isLt
  have hi := i.isLt
  have h0 : ((capGuard G j i : Fin (1 + 3 * (G + 1))) : ℕ) = 1 + 3 * i + j := rfl
  have hne : ((capGuard G j i : Fin (1 + 3 * (G + 1))) : ℕ) ≠ 0 := by rw [h0]; omega
  have hmod : (((capGuard G j i : Fin (1 + 3 * (G + 1))) : ℕ) - 1) % 3 = (j : ℕ) := by
    rw [h0]; omega
  have hdiv : (((capGuard G j i : Fin (1 + 3 * (G + 1))) : ℕ) - 1) / 3 = (i : ℕ) := by
    rw [h0]; omega
  simp only [capTrap, hne, ite_false]
  congr 1
  · funext k
    fin_cases k <;> simp [capX, capA, capB, hmod, hdiv]

theorem capTrap_distinct (G : ℕ) : (capTrap G).Distinct := by
  intro m k l hkl
  have hk3 : (k : ℕ) < 3 := k.isLt
  have hl3 : (l : ℕ) < 3 := l.isLt
  by_cases h0 : (m : ℕ) = 0
  · have hz : capTrap G m = (![capX G 0, capX G 1, capX G 2], ![false, false, false]) := by
      simp [capTrap, h0]
    have hv : ∀ k' : Fin 3, ((capTrap G m).1 k' : ℕ) = (k' : ℕ) := by
      intro k'; rw [hz]; fin_cases k' <;> rfl
    exact Fin.ext (by rw [← hv k, ← hv l, hkl])
  · have hm : (m : ℕ) < 1 + 3 * (G + 1) := m.isLt
    have hj3 : ((m : ℕ) - 1) % 3 < 3 := by omega
    have hv : ∀ k' : Fin 3, ((capTrap G m).1 k' : ℕ)
        = if (k' : ℕ) = 0 then ((m : ℕ) - 1) % 3
          else if (k' : ℕ) = 1 then 3 + 2 * (((m : ℕ) - 1) / 3)
          else 4 + 2 * (((m : ℕ) - 1) / 3) := by
      intro k'; fin_cases k' <;> simp [capTrap, h0, capX, capA, capB]
    have hvk := hv k
    have hvl := hv l
    rw [hkl] at hvk
    refine Fin.ext ?_
    have hk : (k : ℕ) = 0 ∨ (k : ℕ) = 1 ∨ (k : ℕ) = 2 := by omega
    have hl : (l : ℕ) = 0 ∨ (l : ℕ) = 1 ∨ (l : ℕ) = 2 := by omega
    rcases hk with hk | hk | hk <;> rcases hl with hl | hl | hl <;>
      rw [hk] at hvk <;> rw [hl] at hvl <;> simp at hvk hvl <;> omega

/-- [Fable] the satisfying assignment: `x₀` true and every FIRST guard variable true. -/
def capSol (G : ℕ) : Fin (3 + 2 * (G + 1)) → Bool :=
  fun v => decide ((v : ℕ) = 0 ∨ (3 ≤ (v : ℕ) ∧ (v : ℕ) % 2 = 1))

theorem capTrap_satisfiable (G : ℕ) : (capTrap G).satisfiable := by
  refine ⟨capSol G, fun m => ?_⟩
  by_cases h0 : (m : ℕ) = 0
  · exact ⟨0, by simp [capTrap, h0, capSol, capX]⟩
  · have hm : (m : ℕ) < 1 + 3 * (G + 1) := m.isLt
    by_cases hj : ((m : ℕ) - 1) % 3 = 0
    · refine ⟨1, ?_⟩
      have h2 : (3 + 2 * (((m : ℕ) - 1) / 3)) % 2 = 1 := by omega
      simp [capTrap, h0, capSol, capA, h2]
    · refine ⟨0, ?_⟩
      have h3 : ((m : ℕ) - 1) % 3 < 3 := by omega
      have h4 : ¬ (3 ≤ ((m : ℕ) - 1) % 3) := by omega
      simp [capTrap, h0, capSol, capX, hj, h4]

/-- [Fable] at the all-false vertex exactly the first clause is violated. -/
theorem capTrap_viol_allFalse (G : ℕ) :
    violSet (capTrap G) (fun _ => false) = {0} := by
  apply Finset.ext
  intro m
  simp only [violSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h
    by_contra hne
    have h0 : (m : ℕ) ≠ 0 := by
      intro hh; exact hne (Fin.ext hh)
    exact h ⟨0, by simp [capTrap, h0]⟩
  · intro h hcon
    subst h
    obtain ⟨k, hk⟩ := hcon
    fin_cases k <;> simp [capTrap] at hk

/-- [Fable] the guard indices rescued by the flips available after the repair. -/
def capRescued (G : ℕ) (b : Fin (3 + 2 * (G + 1)) → Bool) : Finset (Fin (G + 1)) :=
  Finset.univ.filter fun i => b (capA G i) = true ∨ b (capB G i) = true

/-- [Fable] at most two guards can be rescued: each rescue spends one of the at most three flips, and
    one flip is already spent on the repaired variable. -/
theorem capRescued_card_le (G : ℕ) (b : Fin (3 + 2 * (G + 1)) → Bool)
    (hcard : (trueSet b).card ≤ 3) (j : Fin 3) (hj : b (capX G j) = true) :
    (capRescued G b).card ≤ 2 := by
  classical
  set f : Fin (G + 1) → Fin (3 + 2 * (G + 1)) :=
    fun i => if b (capA G i) = true then capA G i else capB G i with hf
  have hmaps : ∀ i ∈ capRescued G b, f i ∈ (trueSet b).erase (capX G j) := by
    intro i hi
    simp only [capRescued, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine Finset.mem_erase.2 ⟨?_, ?_⟩
    · simp only [hf]
      split_ifs with h
      · simp only [capA, capX, ne_eq, Fin.ext_iff]
        have := j.isLt; omega
      · simp only [capB, capX, ne_eq, Fin.ext_iff]
        have := j.isLt; omega
    · simp only [hf]
      split_ifs with h
      · simpa [trueSet] using h
      · have : b (capB G i) = true := by rcases hi with h' | h' ; exact absurd h' h; exact h'
        simpa [trueSet] using this
  have hinj : ∀ i ∈ capRescued G b, ∀ i' ∈ capRescued G b, f i = f i' → i = i' := by
    intro i _ i' _ h
    simp only [hf] at h
    have hii := i.isLt
    have hii' := i'.isLt
    split_ifs at h with h1 h2 h2 <;>
      simp only [capA, capB, Fin.ext_iff] at h <;>
      exact Fin.ext (by omega)
  have hle := Finset.card_le_card_of_injOn f hmaps hinj
  have herase : ((trueSet b).erase (capX G j)).card = (trueSet b).card - 1 :=
    Finset.card_erase_of_mem (by simpa [trueSet] using hj)
  omega

/-- [Fable] hence at least `G - 1` of the `G+1` guards on the repaired variable stay violated. -/
theorem capTrap_viol_card_ge (G : ℕ) (b : Fin (3 + 2 * (G + 1)) → Bool)
    (hcard : (trueSet b).card ≤ 3) (j : Fin 3) (hj : b (capX G j) = true) :
    G + 1 ≤ (violSet (capTrap G) b).card + 2 := by
  classical
  have hmaps : ∀ i ∈ Finset.univ \ capRescued G b, capGuard G j i ∈ violSet (capTrap G) b := by
    intro i hi
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, capRescued, Finset.mem_filter,
      not_or] at hi
    push Not at hi
    simp only [violSet, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hcon
    obtain ⟨k, hk⟩ := hcon
    rw [capTrap_guard] at hk
    fin_cases k <;> simp_all
  have hinj : ∀ i ∈ Finset.univ \ capRescued G b, ∀ i' ∈ Finset.univ \ capRescued G b,
      capGuard G j i = capGuard G j i' → i = i' := by
    intro i _ i' _ h
    have hii := i.isLt
    have hii' := i'.isLt
    simp only [capGuard, Fin.ext_iff] at h
    exact Fin.ext (by omega)
  have hle := Finset.card_le_card_of_injOn (fun i => capGuard G j i) hmaps hinj
  have hcardsd : (Finset.univ \ capRescued G b).card = (G + 1) - (capRescued G b).card := by
    rw [Finset.card_sdiff, Finset.inter_univ]; simp
  have hres := capRescued_card_le G b hcard j hj
  omega

/-! ### the vertex theorem: no bounded-weight three-flip move lowers the weighted energy -/

/-- [Fable] EUREKA XXVIII — THE WEIGHTED KEYSTONE FAILS AT EVERY CAP.  Fix any weight cap `B ≥ 1` and
    take `G` with `B ≤ G - 1`.  On the satisfiable instance `capTrap G`, for EVERY weight vector with
    values in `[1, B]`, no assignment within three flips of the all-false vertex has lower weighted
    energy.  Clause weights bounded by any function of the instance are therefore not an escape: the
    one violated clause can be repaired, but the repair breaks more guards than the cap can pay for. -/
theorem capTrap_weighted_vertex_trap (G : ℕ) (B : ℝ) (_hB1 : 1 ≤ B) (hBG : B ≤ (G : ℝ) - 1)
    (a : Fin (1 + 3 * (G + 1)) → ℝ) (ha1 : ∀ j, 1 ≤ a j) (haB : ∀ j, a j ≤ B)
    (b : Fin (3 + 2 * (G + 1)) → Bool) (hcard : (trueSet b).card ≤ 3) :
    (capTrap G).toSystem.wEnergy a (spinOf (fun _ => false))
      ≤ (capTrap G).toSystem.wEnergy a (spinOf b) := by
  classical
  have hstart : (capTrap G).toSystem.wEnergy a (spinOf (fun _ => false)) = a 0 := by
    rw [wEnergy_spinOf_eq_sum_viol, capTrap_viol_allFalse]; simp
  by_cases hrep : ∃ j : Fin 3, b (capX G j) = true
  · obtain ⟨j, hj⟩ := hrep
    have hge := capTrap_viol_card_ge G b hcard j hj
    have hcard' : ((G : ℝ) - 1) ≤ ((violSet (capTrap G) b).card : ℝ) := by
      have : (G : ℝ) + 1 ≤ ((violSet (capTrap G) b).card : ℝ) + 2 := by
        exact_mod_cast (by exact_mod_cast hge : ((G + 1 : ℕ) : ℝ) ≤ (((violSet (capTrap G) b).card + 2 : ℕ) : ℝ))
      linarith
    have hlow := violCard_le_wEnergy (capTrap G) ha1 b
    have := haB 0
    rw [hstart]
    linarith
  · push Not at hrep
    have h0 : (0 : Fin (1 + 3 * (G + 1))) ∈ violSet (capTrap G) b := by
      simp only [violSet, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hcon
      obtain ⟨k, hk⟩ := hcon
      rw [capTrap_zero] at hk
      fin_cases k <;> simp at hk
      · exact absurd hk (by simpa using hrep 0)
      · exact absurd hk (by simpa using hrep 1)
      · exact absurd hk (by simpa using hrep 2)
    rw [hstart, wEnergy_spinOf_eq_sum_viol]
    refine Finset.single_le_sum (fun j _ => ?_) h0
    linarith [ha1 j]

end
