import Mathlib
noncomputable section
abbrev Clause3 (n : ℕ) := (Fin 3 → Fin n) × (Fin 3 → Bool)

def Clause3.holds {n : ℕ} (c : Clause3 n) (a : Fin n → Bool) : Prop := ∃ k, a (c.1 k) = !(c.2 k)

instance {n : ℕ} (c : Clause3 n) (a : Fin n → Bool) : Decidable (c.holds a) := by
  unfold Clause3.holds; infer_instance

abbrev Formula3 (n m : ℕ) := Fin m → Clause3 n

def Formula3.satBy {n m : ℕ} (F : Formula3 n m) (a : Fin n → Bool) : Prop := ∀ j, (F j).holds a

def trueSet {n : ℕ} (b : Fin n → Bool) : Finset (Fin n) := Finset.univ.filter fun i => b i = true

def capX (G : ℕ) (j : Fin 3) : Fin (3 + 2 * (G + 1)) := ⟨j, by have := j.isLt; omega⟩

def capA (G : ℕ) (i : Fin (G + 1)) : Fin (3 + 2 * (G + 1)) := ⟨3 + 2 * i, by have := i.isLt; omega⟩

def capB (G : ℕ) (i : Fin (G + 1)) : Fin (3 + 2 * (G + 1)) := ⟨4 + 2 * i, by have := i.isLt; omega⟩

def capGuard (G : ℕ) (j : Fin 3) (i : Fin (G + 1)) : Fin (1 + 3 * (G + 1)) :=
  ⟨1 + 3 * i + j, by have := i.isLt; have := j.isLt; omega⟩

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

def capSol (G : ℕ) : Fin (3 + 2 * (G + 1)) → Bool :=
  fun v => decide ((v : ℕ) = 0 ∨ (3 ≤ (v : ℕ) ∧ (v : ℕ) % 2 = 1))

def violSet {n m : ℕ} (F : Formula3 n m) (b : Fin n → Bool) : Finset (Fin m) :=
  Finset.univ.filter fun j => ¬ (F j).holds b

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

def capRescued (G : ℕ) (b : Fin (3 + 2 * (G + 1)) → Bool) : Finset (Fin (G + 1)) :=
  Finset.univ.filter fun i => b (capA G i) = true ∨ b (capB G i) = true

def hammingLe {n : ℕ} (b b' : Fin n → Bool) (k : ℕ) : Prop :=
  (Finset.univ.filter fun i => b i ≠ b' i).card ≤ k
theorem capRescued_card_budget (G : ℕ) (b : Fin (3 + 2 * (G + 1)) → Bool)
    (j : Fin 3) (hj : b (capX G j) = true) :
    (capRescued G b).card + 1 ≤ (trueSet b).card := by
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
  have hpos : 0 < (trueSet b).card := Finset.card_pos.mpr ⟨_, by simpa [trueSet] using hj⟩
  omega

/-! # §113 [Codex] Exact Hamming geometry of the capTrap plateau. -/

/-- The satisfying witness already used in the original existence proof. -/
theorem capSol_satBy (G : ℕ) : (capTrap G).satBy (capSol G) := by
  intro m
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

/-- An arbitrary subset of the first guards is prepared, while all core bits remain false. -/
def capPrepared (G : ℕ) (s : Finset (Fin (G+1))) (v : Fin (3 + 2*(G+1))) : Bool :=
  decide (v ∈ s.image (capA G))

theorem capA_injective (G : ℕ) : Function.Injective (capA G) := by
  intro i j h
  apply Fin.ext
  have := congrArg Fin.val h
  simp only [capA] at this
  omega

theorem capPrepared_core (G : ℕ) (s : Finset (Fin (G+1))) (j : Fin 3) :
    capPrepared G s (capX G j) = false := by
  simp only [capPrepared, decide_eq_false_iff_not, Finset.mem_image]
  rintro ⟨i, _, h⟩
  have := congrArg Fin.val h
  simp only [capA, capX] at this
  have := j.isLt
  omega

theorem capPrepared_violSet (G : ℕ) (s : Finset (Fin (G+1))) :
    violSet (capTrap G) (capPrepared G s) = {0} :=
  capTrap_viol_of_no_repair _ _ (capPrepared_core G s)

theorem capPrepared_trueSet (G : ℕ) (s : Finset (Fin (G+1))) :
    trueSet (capPrepared G s) = s.image (capA G) := by
  ext i
  simp [trueSet, capPrepared]

theorem capSol_trueSet (G : ℕ) :
    trueSet (capSol G) = insert (capX G 0) (Finset.univ.image (capA G)) := by
  ext v
  simp only [trueSet, Finset.mem_filter, Finset.mem_univ, true_and, capSol,
    decide_eq_true_eq, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (h | ⟨hmin, hodd⟩)
    · exact Or.inl (Fin.ext h)
    · right
      have := v.isLt
      refine ⟨⟨(v.val - 3)/2, by omega⟩, Fin.ext ?_⟩
      simp only [capA]
      omega
  · rintro (rfl | ⟨i, rfl⟩)
    · exact Or.inl rfl
    · right
      simp only [capA]
      omega

theorem capSol_trueSet_card (G : ℕ) : (trueSet (capSol G)).card = G+2 := by
  have hx : capX G 0 ∉ Finset.univ.image (capA G) := by
    simpa [capPrepared] using capPrepared_core G Finset.univ 0
  rw [capSol_trueSet, Finset.card_insert_of_notMem hx, Finset.card_image_of_injective _ (capA_injective G)]
  simp

theorem capTrap_solution_weight_lower (G : ℕ) (b : Fin (3+2*(G+1)) → Bool)
    (hs : (capTrap G).satBy b) : G+2 ≤ (trueSet b).card := by
  obtain ⟨k, hk⟩ := hs 0
  rw [capTrap_zero] at hk
  have hex : ∃ j, b (capX G j) = true := by
    fin_cases k
    · exact ⟨0, by simpa using hk⟩
    · exact ⟨1, by simpa using hk⟩
    · exact ⟨2, by simpa using hk⟩
  obtain ⟨j, hj⟩ := hex
  have hall : capRescued G b = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    obtain ⟨k, hk⟩ := hs (capGuard G j i)
    rw [capTrap_guard] at hk
    simp only [capRescued, Finset.mem_filter, Finset.mem_univ, true_and]
    fin_cases k
    · simp [hj] at hk
    · exact Or.inl (by simpa using hk)
    · exact Or.inr (by simpa using hk)
  have bound := capRescued_card_budget G b j hj
  rw [hall, Finset.card_univ, Fintype.card_fin] at bound
  omega

/-- Exact nearest-solution radius on every prepared vertex, including the all-false start. -/
theorem capPrepared_solution_radius_iff (G : ℕ) (s : Finset (Fin (G+1))) (r : ℕ) :
    (∃ b, (capTrap G).satBy b ∧ hammingLe (capPrepared G s) b r) ↔ G+2 ≤ s.card+r := by
  classical
  let P := capPrepared G s
  have hcard : (trueSet P).card = s.card := by
    rw [capPrepared_trueSet, Finset.card_image_of_injective _ (capA_injective G)]
  constructor
  · rintro ⟨b, hs, hr⟩
    let D := Finset.univ.filter fun i => P i ≠ b i
    have hd : D.card ≤ r := hr
    have hsub : trueSet b ⊆ trueSet P ∪ D := by
      intro i hi
      have ht : b i = true := by simpa [trueSet] using hi
      cases hp : P i <;> simp [trueSet, D, hp, ht]
    have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hl := capTrap_solution_weight_lower G b hs
    omega
  · intro hr
    refine ⟨capSol G, capSol_satBy G, ?_⟩
    have hsub : trueSet P ⊆ trueSet (capSol G) := by
      rw [capPrepared_trueSet, capSol_trueSet]
      exact (Finset.image_subset_image (Finset.subset_univ s)).trans (Finset.subset_insert ..)
    have heq : (Finset.univ.filter fun i => P i ≠ capSol G i) = trueSet (capSol G) \ trueSet P := by
      ext i
      have hi : P i = true → capSol G i = true := by simpa [trueSet] using (@hsub i)
      cases h : P i <;> cases h' : capSol G i <;> simp_all [trueSet]
    change (Finset.univ.filter fun i => P i ≠ capSol G i).card ≤ r
    rw [heq, Finset.card_sdiff_of_subset hsub, hcard, capSol_trueSet_card]
    omega

/-- Preparing one more guard changes at most one spin, while the violated set stays fixed. -/
theorem capPrepared_one_step (G : ℕ) (s : Finset (Fin (G+1))) (i : Fin (G+1)) :
    hammingLe (capPrepared G s) (capPrepared G (insert i s)) 1 := by
  unfold hammingLe
  have hsub : (Finset.univ.filter fun v => capPrepared G s v ≠ capPrepared G (insert i s) v)
      ⊆ {capA G i} := by
    intro v hv
    by_contra h
    have hne : v ≠ capA G i := by simpa using h
    simp [capPrepared, Finset.image_insert, hne] at hv
  simpa using Finset.card_le_card hsub

/-- No function of the violated set gives the exact nearest-solution radius even on this one formula. -/
theorem capTrap_radius_not_violation_function (G : ℕ) :
    ¬ ∃ f : Finset (Fin (1+3*(G+1))) → ℕ, ∀ b r,
      (f (violSet (capTrap G) b) ≤ r ↔ ∃ a, (capTrap G).satBy a ∧ hammingLe b a r) := by
  rintro ⟨f, hf⟩
  have h0 := (hf (capPrepared G ∅) 1).trans (capPrepared_solution_radius_iff G ∅ 1)
  have h1 := (hf (capPrepared G Finset.univ) 1).trans (capPrepared_solution_radius_iff G Finset.univ 1)
  simp only [capPrepared_violSet, Finset.card_empty, Finset.card_univ, Fintype.card_fin] at h0 h1
  omega

/-- Every subset gives a distinct assignment on the same energy plateau. -/
theorem capPrepared_injective (G : ℕ) : Function.Injective (capPrepared G) := by
  intro s t h
  have he := congrArg trueSet h
  rw [capPrepared_trueSet, capPrepared_trueSet] at he
  exact Finset.image_injective (capA_injective G) he

theorem capTrap_plateau_exponential (G : ℕ) :
    ∃ A : Finset (Fin (3+2*(G+1)) → Bool), A.card = 2^(G+1) ∧
      ∀ b ∈ A, violSet (capTrap G) b = {0} := by
  classical
  refine ⟨Finset.univ.image (capPrepared G), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (capPrepared_injective G)]
    simp
  · intro b hb
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hb
    exact capPrepared_violSet G s

/-- A general radius-feasibility test includes SAT as its full-radius case. -/
theorem formula_full_hamming_ball_iff {n m : ℕ} (F : Formula3 n m) (b : Fin n → Bool) :
    (∃ a, F.satBy a ∧ hammingLe b a n) ↔ ∃ a, F.satBy a := by
  constructor
  · rintro ⟨a, hs, _⟩
    exact ⟨a, hs⟩
  · rintro ⟨a, hs⟩
    refine ⟨a, hs, ?_⟩
    unfold hammingLe
    simpa using Finset.card_filter_le Finset.univ (fun i => b i ≠ a i)
