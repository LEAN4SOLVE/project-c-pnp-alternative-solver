/-! # §130  [Sonnet 2026-11-29T21:00:00Z]  BOUNDED-RADIUS BRANCHING SEARCH (Answer Group C B-162/B-157; JQ57 positive case; Szeider-type 3^d search), ALL n, m, d.
The Part C review records this argument as 'outside the Lean theorem count'; here it is a theorem.  Correctness (`s130_radSearch_iff`), cost (`s130_radNodes_le`), the polynomial regime (`s130_poly_radius`), energy-one escape (`s130_energy_one_escape`), and the failure of radius three on the capTrap vertex (`s130_capTrap_radius_three_fails`).  Nothing is claimed about unbounded radius: `s130_radSearch_n_decides_sat` shows radius n is brute force. -/

section Radius130

/-- [Sonnet §130] Hamming distance between two assignments. -/
def hdist130 {n : ℕ} (a b : Fin n → Bool) : ℕ := (Finset.univ.filter fun i => a i ≠ b i).card

/-- flip one coordinate. -/
def flip130 {n : ℕ} (b : Fin n → Bool) (i : Fin n) : Fin n → Bool := Function.update b i (!b i)

/-- [Sonnet §130] bounded-radius branching search. -/
def radSearch130 {n m : ℕ} (F : Formula3 n m) : ℕ → (Fin n → Bool) → Bool
  | 0, b => decide (F.satBy b)
  | d + 1, b =>
    match (List.finRange m).find? (fun j => decide (¬ (F j).holds b)) with
    | none => true
    | some j => decide (∃ k : Fin 3, radSearch130 F d (flip130 b ((F j).1 k)) = true)

/-- number of search nodes (all three branches counted). -/
def radNodes130 {n m : ℕ} (F : Formula3 n m) : ℕ → (Fin n → Bool) → ℕ
  | 0, _ => 1
  | d + 1, b =>
    match (List.finRange m).find? (fun j => decide (¬ (F j).holds b)) with
    | none => 1
    | some j => 1 + ∑ k : Fin 3, radNodes130 F d (flip130 b ((F j).1 k))

theorem hdist130_flip_toward {n : ℕ} (b a : Fin n → Bool) (i : Fin n) (hi : b i ≠ a i) :
    hdist130 (flip130 b i) a + 1 ≤ hdist130 b a := by
  unfold hdist130 flip130
  have hsub : (Finset.univ.filter fun x => Function.update b i (!b i) x ≠ a x)
      ⊆ (Finset.univ.filter fun x => b x ≠ a x).erase i := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hx ⊢
    by_cases hxi : x = i
    · subst hxi
      simp only [Function.update_self] at hx
      exfalso; revert hx hi
      cases b x <;> cases a x <;> simp
    · rw [Function.update_of_ne hxi] at hx
      exact ⟨hxi, hx⟩
  have hmem : i ∈ (Finset.univ.filter fun x => b x ≠ a x) := by simp [hi]
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hmem] at h1
  have hpos : 0 < (Finset.univ.filter fun x => b x ≠ a x).card := Finset.card_pos.mpr ⟨i, hmem⟩
  omega

theorem hdist130_flip_back {n : ℕ} (b a : Fin n → Bool) (i : Fin n) :
    hdist130 b a ≤ hdist130 (flip130 b i) a + 1 := by
  unfold hdist130 flip130
  have hsub : (Finset.univ.filter fun x => b x ≠ a x)
      ⊆ insert i (Finset.univ.filter fun x => Function.update b i (!b i) x ≠ a x) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hx ⊢
    by_cases hxi : x = i
    · exact Or.inl hxi
    · right; rw [Function.update_of_ne hxi]; exact hx
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- [Sonnet §130] CORRECTNESS for all `n`, `m`, radii: the search succeeds exactly when a satisfying assignment lies
within Hamming distance `d` of the start. -/
theorem s130_radSearch_iff {n m : ℕ} (F : Formula3 n m) :
    ∀ (d : ℕ) (b : Fin n → Bool), radSearch130 F d b = true ↔ ∃ a, F.satBy a ∧ hdist130 b a ≤ d := by
  intro d
  induction d with
  | zero =>
    intro b
    simp only [radSearch130, decide_eq_true_eq]
    constructor
    · intro h; exact ⟨b, h, by simp [hdist130]⟩
    · rintro ⟨a, ha, hd⟩
      have h0 : (Finset.univ.filter fun i => b i ≠ a i) = ∅ :=
        Finset.card_eq_zero.mp (by simpa [hdist130] using hd)
      have : b = a := by
        funext i
        by_contra hne
        have : i ∈ (Finset.univ.filter fun i => b i ≠ a i) := by simp [hne]
        rw [h0] at this; simp at this
      subst this; exact ha
  | succ d ih =>
    intro b
    unfold radSearch130
    rcases hf : (List.finRange m).find? (fun j => decide (¬ (F j).holds b)) with _ | j
    · have hall : ∀ j, (F j).holds b := by
        intro j; have := (List.find?_eq_none.mp hf) j (List.mem_finRange j); simpa using this
      simp only [true_iff]
      exact ⟨b, hall, by simp [hdist130]⟩
    · have hj : ¬ (F j).holds b := by simpa using List.find?_some hf
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨k, hk⟩
        obtain ⟨a, ha, hd⟩ := (ih _).mp hk
        exact ⟨a, ha, by have := hdist130_flip_back b a ((F j).1 k); omega⟩
      · rintro ⟨a, ha, hd⟩
        obtain ⟨k, hk⟩ := ha j
        have hb : ∀ k', b ((F j).1 k') ≠ !((F j).2 k') := fun k' h => hj ⟨k', h⟩
        have hne : b ((F j).1 k) ≠ a ((F j).1 k) := by
          intro h; exact hb k (h.trans hk)
        exact ⟨k, (ih _).mpr ⟨a, ha, by have := hdist130_flip_toward b a _ hne; omega⟩⟩

/-- [Sonnet §130] COST: the search tree has at most `(3^(d+1)-1)/2` nodes, for every formula and start. -/
theorem s130_radNodes_le {n m : ℕ} (F : Formula3 n m) :
    ∀ (d : ℕ) (b : Fin n → Bool), 2 * radNodes130 F d b + 1 ≤ 3 ^ (d + 1) := by
  intro d
  induction d with
  | zero => intro b; simp [radNodes130]
  | succ d ih =>
    intro b
    unfold radNodes130
    rcases hf : (List.finRange m).find? (fun j => decide (¬ (F j).holds b)) with _ | j
    · simp only; have : 1 ≤ 3 ^ (d + 1 + 1) := Nat.one_le_pow _ _ (by norm_num); omega
    · simp only
      have h3 : ∑ k : Fin 3, radNodes130 F d (flip130 b ((F j).1 k)) ≤ 3 * ((3 ^ (d + 1) - 1) / 2) := by
        calc _ ≤ ∑ _k : Fin 3, ((3 ^ (d + 1) - 1) / 2) :=
              Finset.sum_le_sum fun k _ => by have := ih (flip130 b ((F j).1 k)); omega
          _ = 3 * ((3 ^ (d + 1) - 1) / 2) := by simp
      have hodd : 3 ^ (d + 1) % 2 = 1 := by
        rw [Nat.pow_mod]; norm_num
      have hpow : 3 ^ (d + 1 + 1) = 3 * 3 ^ (d + 1) := by ring
      omega

/-- [Sonnet §130] a radius-`n` search decides satisfiability, so the tree bound is the brute-force bound `3^(n+1)`. -/
theorem s130_radSearch_n_decides_sat {n m : ℕ} (F : Formula3 n m) (b : Fin n → Bool) :
    radSearch130 F n b = true ↔ F.satisfiable := by
  rw [s130_radSearch_iff]
  constructor
  · rintro ⟨a, ha, _⟩; exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, ha, by
      unfold hdist130
      calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = n := by simp⟩

/-- [Sonnet §130] POLYNOMIAL REGIME: when `3^d ≤ N^c` the search tree has at most `3 N^c` nodes.  So deciding whether a
satisfying assignment lies within radius `d` is polynomial for every `d` with `3^d ≤ N^c` (logarithmic radius). -/
theorem s130_poly_radius {n m : ℕ} (F : Formula3 n m) (d c N : ℕ) (hd : 3 ^ d ≤ N ^ c) (b : Fin n → Bool) :
    radNodes130 F d b ≤ 3 * N ^ c := by
  have h := s130_radNodes_le F d b
  have : 3 ^ (d + 1) = 3 * 3 ^ d := by ring
  omega

/-- [Sonnet §130] energy-one escape: at a vertex with exactly one violated clause an improving move within radius `d`
exists exactly when a SOLUTION lies within radius `d`, so the same polynomial-for-logarithmic-radius search decides escape. -/
theorem s130_energy_one_escape {n m : ℕ} (F : Formula3 n m) (b : Fin n → Bool)
    (hb : (violSet F b).card = 1) (d : ℕ) :
    radSearch130 F d b = true ↔ ∃ a, hdist130 b a ≤ d ∧ (violSet F a).card < (violSet F b).card := by
  rw [s130_radSearch_iff]
  constructor
  · rintro ⟨a, ha, hd⟩
    refine ⟨a, hd, ?_⟩
    have : violSet F a = ∅ := by
      ext j; simp [violSet]; exact ha j
    rw [this, hb]; simp
  · rintro ⟨a, hd, hlt⟩
    refine ⟨a, fun j => ?_, hd⟩
    by_contra hj
    have : j ∈ violSet F a := by simp [violSet, hj]
    have := Finset.card_pos.mpr ⟨j, this⟩
    omega


/-- [Sonnet §130] the search is genuinely exponential on the trap: at the energy-one all-false vertex of `capTrap G` the
radius-three search FAILS although the formula is satisfiable (combines §123 with the search). -/
theorem s130_capTrap_radius_three_fails (G : ℕ) (hG : 3 ≤ G) :
    radSearch130 (capTrap G) 3 (fun _ => false) = false := by
  by_contra hne
  have htrue : radSearch130 (capTrap G) 3 (fun _ => false) = true := by simpa using hne
  obtain ⟨a, ha, hd⟩ := (s130_radSearch_iff (capTrap G) 3 _).mp htrue
  have hcard : (trueSet a).card ≤ 3 := by
    have : hdist130 (fun _ => false) a = (trueSet a).card := by
      unfold hdist130 trueSet
      congr 1; ext i; simp
    omega
  have h1 := s123_no_improving_flip_le_three G hG a hcard
  have h0 : (capTrap G).toSystem.totalEnergy (spinOf a) = 0 := by
    rw [totalEnergy_spinOf_eq_violCard]
    have : violSet (capTrap G) a = ∅ := by
      ext j; simp [violSet]; exact ha j
    simp [this]
  have h2 := (s123_keystone_vertex_no G hG).2.1
  rw [h2, h0] at h1
  norm_num at h1

end Radius130
