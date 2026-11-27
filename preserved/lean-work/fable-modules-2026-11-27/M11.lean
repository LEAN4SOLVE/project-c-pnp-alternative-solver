import Base
set_option linter.style.longLine false

noncomputable section

/-! # §93  [Fable] EUREKA XIV — THE SPARSE-DESCENT PROGRAMME IS INTERIOR-ONLY, AND BOTH HALVES NOW HAVE
WITNESSES.  §87 proved that on a satisfiable system at every INTERIOR point of positive energy some
`{1,2,3}`-sparse coefficient is non-zero, and §88 turned each case into a descending move.  This section
settles how far that reaches, with two explicit formulas:

* **The interior witness** (answering Sonnet's test for `Keystone_C1`, and Sheet 003 claims 088/090/095/099):
  two disjoint XOR blocks give a SATISFIABLE formula and an interior point where the energy is exactly `1`
  — so the decoder does NOT fire — the gradient vanishes, and EVERY pair coefficient vanishes, so the
  sheet's `O(1)` two-sparse pair-flip escape `v = e_i - sign(H_ij) e_j` has nothing to act on.  Only a
  three-coordinate move escapes, and it does.
* **The boundary witness** (the stall the §89 census measured): a SATISFIABLE 8-variable 9-clause formula
  and a Boolean vertex of energy `≥ 1` at which NO move of one, two or three coordinates inside the box
  lowers the energy at all — because every satisfying assignment is at Hamming distance `≥ 4`.  At a
  vertex the `{1,2,3}`-sparse moves are the `≤ 3`-flips, and the box minimum over any such subcube is
  attained at one of its `≤ 8` vertices (the minimum principle proved here).

Together: the sparse programme of Path PNP-1 / Path C-1 is sound in the open box and provably fails at the
boundary.  All lemmas hold for every `N`, `M` and every weight vector; the two witnesses are explicit. -/

/-- [Fable] the weighted energy is the convex interpolation of its two endpoint values in any coordinate:
    `E(x_i := t) = ((1+t)/2) E(x_i := 1) + ((1-t)/2) E(x_i := -1)`.  All `N`, `M`, every point, every `t`. -/
theorem wEnergy_interp {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct) (a : Fin M → ℝ)
    (x : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    S.wEnergy a (Function.update x i t)
      = ((1 + t) / 2) * S.wEnergy a (Function.update x i 1)
        + ((1 - t) / 2) * S.wEnergy a (Function.update x i (-1)) := by
  rw [wEnergy_update_exact S hD a x i t, wEnergy_update_exact S hD a x i 1,
    wEnergy_update_exact S hD a x i (-1)]
  ring

theorem convex_ge {c A B w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hA : c ≤ A) (hB : c ≤ B) :
    c ≤ w * A + (1 - w) * B := by nlinarith

theorem wEnergy_one {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ) :
    S.wEnergy (fun _ => 1) x = S.totalEnergy x := by
  unfold ClauseSystem.wEnergy ClauseSystem.totalEnergy
  exact Finset.sum_congr rfl fun m _ => one_mul _

/-- [Fable] MINIMUM PRINCIPLE, one coordinate: on a box segment the energy is at least the smaller of its
    two endpoint values. -/
theorem wEnergy_ge_of_endpoints_one {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct) (a : Fin M → ℝ)
    (x : Fin N → ℝ) (i : Fin N) {t c : ℝ} (ht : InBox t)
    (h1 : c ≤ S.wEnergy a (Function.update x i 1)) (h2 : c ≤ S.wEnergy a (Function.update x i (-1))) :
    c ≤ S.wEnergy a (Function.update x i t) := by
  rw [wEnergy_interp S hD a x i t]
  have hw0 : 0 ≤ (1 + t) / 2 := by have := ht.1; linarith
  have hw1 : (1 + t) / 2 ≤ 1 := by have := ht.2; linarith
  have he : (1 - t) / 2 = 1 - (1 + t) / 2 := by ring
  rw [he]
  exact convex_ge hw0 hw1 h1 h2

/-- [Fable] THE BOX MINIMUM PRINCIPLE, any number of coordinates (no distinctness needed): if a box point
    `y` has all coordinates outside a finite set `T` already at `±1`, then the energy at `y` is at least
    the least energy over the VERTICES that agree with `y` outside `T`.  Induction on `T`, using only that
    the energy is affine in each coordinate.  This is what makes a Boolean vertex a genuine trap: a bound
    on the `≤ k`-flips bounds the whole `k`-coordinate subcube of the box. -/
theorem wEnergy_ge_of_vertices {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct) (a : Fin M → ℝ)
    (c : ℝ) : ∀ (T : Finset (Fin N)) (y : Fin N → ℝ), (∀ i, InBox (y i)) →
      (∀ i, i ∉ T → y i = 1 ∨ y i = -1) →
      (∀ z : Fin N → ℝ, (∀ i, z i = 1 ∨ z i = -1) → (∀ i, i ∉ T → z i = y i) →
        c ≤ S.wEnergy a z) →
      c ≤ S.wEnergy a y := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro y _ hvert hz
    exact hz y (fun i => hvert i (by simp)) (fun i _ => rfl)
  | insert i₀ T' hi₀ ih =>
    intro y hbox hvert hz
    have hy : y = Function.update y i₀ (y i₀) := by
      funext j; by_cases h : j = i₀
      · subst h; simp
      · rw [Function.update_of_ne h]
    have hstep : ∀ u : ℝ, (u = 1 ∨ u = -1) →
        c ≤ S.wEnergy a (Function.update y i₀ u) := by
      intro u hu
      refine ih (Function.update y i₀ u) (fun i => ?_) (fun i hi => ?_) (fun z hzv hzi => ?_)
      · by_cases h : i = i₀
        · subst h; rw [Function.update_self]
          rcases hu with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
        · rw [Function.update_of_ne h]; exact hbox i
      · by_cases h : i = i₀
        · subst h; rw [Function.update_self]; exact hu
        · rw [Function.update_of_ne h]
          exact hvert i (fun hmem => by
            rcases Finset.mem_insert.1 hmem with h' | h'
            · exact h h'
            · exact hi h')
      · refine hz z hzv (fun i hi => ?_)
        have hi' : i ∉ T' := fun hmem => hi (Finset.mem_insert_of_mem hmem)
        have hine : i ≠ i₀ := fun h => hi (by rw [h]; exact Finset.mem_insert_self i₀ T')
        rw [hzi i hi', Function.update_of_ne hine]
    rw [hy]
    exact wEnergy_ge_of_endpoints_one S hD a y i₀ (hbox i₀)
      (hstep 1 (Or.inl rfl)) (hstep (-1) (Or.inr rfl))

/-! ### the vertex bridge: a violated clause at a Boolean vertex costs exactly one unit of energy -/

theorem spinOf_update_true {n : ℕ} (b : Fin n → Bool) (i : Fin n) :
    Function.update (spinOf b) i 1 = spinOf (Function.update b i true) := by
  funext j
  by_cases h : j = i
  · subst h; simp [spinOf]
  · simp [Function.update_of_ne h, spinOf]

theorem spinOf_update_false {n : ℕ} (b : Fin n → Bool) (i : Fin n) :
    Function.update (spinOf b) i (-1) = spinOf (Function.update b i false) := by
  funext j
  by_cases h : j = i
  · subst h; simp [spinOf]
  · simp [Function.update_of_ne h, spinOf]

/-- [Fable] at a Boolean vertex a violated clause has energy exactly `1`. -/
theorem clauseEnergy_eq_one_of_not_clauseSat {N M : ℕ} (S : ClauseSystem N M) (hW : S.WellFormed)
    {x : Fin N → ℝ} (hx : IsBoolVertex x) {m : Fin M} (h : ¬ S.ClauseSat x m) :
    S.clauseEnergy x m = 1 := by
  unfold ClauseSystem.clauseEnergy
  refine Finset.prod_eq_one fun k _ => ?_
  have hne : S.q m k * x (S.v m k) ≠ 1 := fun he => h ⟨k, he⟩
  rcases hW m k with hq | hq
  · rcases hx (S.v m k) with hv | hv
    · rw [hq, hv] at hne; norm_num at hne
    · rw [hq, hv]; unfold literalDefect; norm_num
  · rcases hx (S.v m k) with hv | hv
    · rw [hq, hv]; unfold literalDefect; norm_num
    · rw [hq, hv] at hne; norm_num at hne

/-- [Fable] hence a Boolean vertex that violates some clause has total energy at least `1`. -/
theorem one_le_totalEnergy_of_violated_vertex {N M : ℕ} (S : ClauseSystem N M) (hW : S.WellFormed)
    {x : Fin N → ℝ} (hx : IsBoolVertex x) {m : Fin M} (h : ¬ S.ClauseSat x m) :
    1 ≤ S.totalEnergy x := by
  unfold ClauseSystem.totalEnergy
  calc (1 : ℝ) = S.clauseEnergy x m := (clauseEnergy_eq_one_of_not_clauseSat S hW hx h).symm
    _ ≤ ∑ m' : Fin M, S.clauseEnergy x m' :=
        Finset.single_le_sum (f := fun m' => S.clauseEnergy x m')
          (fun m' _ => clauseEnergy_nonneg_of_boolVertex S hW hx m') (Finset.mem_univ m)

theorem one_le_totalEnergy_spinOf_of_not_satBy {n m : ℕ} (F : Formula3 n m) {b : Fin n → Bool}
    (h : ¬ F.satBy b) : 1 ≤ F.toSystem.totalEnergy (spinOf b) := by
  unfold Formula3.satBy at h
  push Not at h
  obtain ⟨j, hj⟩ := h
  refine one_le_totalEnergy_of_violated_vertex F.toSystem F.toSystem_wellFormed
    (spinOf_isBoolVertex b) (m := j) ?_
  rw [F.clauseSat_spinOf_iff b j]
  exact hj

/-! ### the INTERIOR witness: two XOR blocks — energy exactly 1, zero gradient, zero pair coefficients -/

/-- [Fable] two disjoint XOR blocks: `x₀⊕x₁⊕x₂ = 1` and `x₃⊕x₄⊕x₅ = 1`, eight clauses on six variables. -/
def doubleXor : Formula3 6 8 := ![
  (![0, 1, 2], ![false, false, false]), (![0, 1, 2], ![false, true, true]),
  (![0, 1, 2], ![true, false, true]),   (![0, 1, 2], ![true, true, false]),
  (![3, 4, 5], ![false, false, false]), (![3, 4, 5], ![false, true, true]),
  (![3, 4, 5], ![true, false, true]),   (![3, 4, 5], ![true, true, false])]

theorem doubleXor_distinct : doubleXor.Distinct := by
  have h : ∀ j : Fin 8, ∀ k l : Fin 3, (doubleXor j).1 k = (doubleXor j).1 l → k = l := by decide
  intro j k l hkl
  exact h j k l hkl

theorem doubleXor_satisfiable : doubleXor.satisfiable := by decide

/-- [Fable] the closed form: `E(x) = 1 - (x₀x₁x₂ + x₃x₄x₅)/2`, for every point. -/
theorem doubleXor_energy (x : Fin 6 → ℝ) :
    doubleXor.toSystem.totalEnergy x = 1 - (x 0 * x 1 * x 2 + x 3 * x 4 * x 5) / 2 := by
  simp [doubleXor, ClauseSystem.totalEnergy, Formula3.toSystem, ClauseSystem.clauseEnergy,
    Fin.sum_univ_succ, Fin.prod_univ_succ, literalDefect]
  ring

/-- [Fable] THE INTERIOR WITNESS (Sheet 003 claims 088/090/095/099, and Sonnet's `Keystone_C1` test):
    at the centroid of this SATISFIABLE formula the energy is exactly `1` — the decoder does not fire —
    while the energy is CONSTANT `1` along every one- and two-coordinate subcube through that point, so no
    one- or two-sparse move changes it at all and the sheet's `O(1)` pair-flip escape has nothing to act
    on.  The three-coordinate diagonal move escapes immediately, to `1 - t³/2`. -/
theorem doubleXor_interior_trap :
    doubleXor.satisfiable ∧
    doubleXor.toSystem.totalEnergy (fun _ => 0) = 1 ∧
    (∀ (i : Fin 6) (t : ℝ), doubleXor.toSystem.totalEnergy
        (Function.update (fun _ => 0) i t) = 1) ∧
    (∀ (i j : Fin 6) (s t : ℝ), doubleXor.toSystem.totalEnergy
        (Function.update (Function.update (fun _ => (0 : ℝ)) i s) j t) = 1) ∧
    (∀ t : ℝ, 0 < t → doubleXor.toSystem.totalEnergy
        (fun i => if i = 0 ∨ i = 1 ∨ i = 2 then t else 0) = 1 - t ^ 3 / 2) := by
  refine ⟨doubleXor_satisfiable, ?_, ?_, ?_, ?_⟩
  · rw [doubleXor_energy]; norm_num
  · intro i t
    rw [doubleXor_energy]
    fin_cases i <;> simp
  · intro i j s t
    rw [doubleXor_energy]
    fin_cases i <;> fin_cases j <;> simp
  · intro t _
    rw [doubleXor_energy]
    norm_num
    ring

/-! ### the BOUNDARY witness: a satisfiable formula with a `≤ 3`-flip-trapped vertex of energy `≥ 1` -/

/-- [Fable] eight variables, nine clauses, found by `rust/search_flip_minima.rs` and minimised there. -/
def flipTrap : Formula3 8 9 := ![
  (![0, 3, 7], ![false, false, true]),
  (![7, 6, 4], ![false, false, false]),
  (![4, 7, 5], ![false, true, false]),
  (![7, 0, 3], ![false, true, false]),
  (![7, 4, 6], ![false, true, false]),
  (![0, 6, 3], ![false, true, false]),
  (![3, 6, 1], ![true, true, false]),
  (![6, 2, 1], ![true, false, true]),
  (![2, 6, 7], ![false, false, true])]

theorem flipTrap_distinct : flipTrap.Distinct := by
  have h : ∀ j : Fin 9, ∀ k l : Fin 3, (flipTrap j).1 k = (flipTrap j).1 l → k = l := by decide
  intro j k l hkl
  exact h j k l hkl

theorem flipTrap_satisfiable : flipTrap.satisfiable := by decide

/-- [Fable] the variables set to `true` by an assignment. -/
def trueSet {n : ℕ} (b : Fin n → Bool) : Finset (Fin n) := Finset.univ.filter fun i => b i = true

set_option maxRecDepth 20000 in
/-- [Fable] EVERY satisfying assignment of `flipTrap` has at least four `true` variables: the solutions are
    at Hamming distance at least four from the all-false vertex.  Checked over all 256 assignments. -/
theorem flipTrap_solutions_far : ∀ b : Fin 8 → Bool, flipTrap.satBy b → 4 ≤ (trueSet b).card := by
  decide

/-- [Fable] changing at most three coordinates of the all-false vertex leaves at most three `true`s. -/
theorem trueSet_update_three_card_le {n : ℕ} (i j k : Fin n) (bi bj bk : Bool) :
    (trueSet (Function.update (Function.update
      (Function.update (fun _ => false) i bi) j bj) k bk)).card ≤ 3 := by
  classical
  have hsub : trueSet (Function.update (Function.update
      (Function.update (fun _ => false) i bi) j bj) k bk) ⊆ {i, j, k} := by
    intro l hl
    have hval : (Function.update (Function.update
        (Function.update (fun _ => false) i bi) j bj) k bk) l = true := by
      simpa [trueSet] using hl
    by_contra hcon
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcon
    obtain ⟨hi, hj, hk⟩ := hcon
    rw [Function.update_of_ne hk, Function.update_of_ne hj, Function.update_of_ne hi] at hval
    exact absurd hval (by simp)
  calc (trueSet (Function.update (Function.update
        (Function.update (fun _ => false) i bi) j bj) k bk)).card
      ≤ ({i, j, k} : Finset (Fin n)).card := Finset.card_le_card hsub
    _ ≤ 3 := by
        refine le_trans (Finset.card_insert_le _ _) ?_
        refine Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) ?_)
        simp

/-- [Fable] hence no assignment within three flips of the all-false vertex satisfies the formula. -/
theorem flipTrap_three_flips_all_violate (i j k : Fin 8) (bi bj bk : Bool) :
    ¬ flipTrap.satBy (Function.update (Function.update
        (Function.update (fun _ => false) i bi) j bj) k bk) := by
  intro hsat
  have h4 := flipTrap_solutions_far _ hsat
  have h3 := trueSet_update_three_card_le i j k bi bj bk
  omega

/-- [Fable] THE BOUNDARY WITNESS: on this SATISFIABLE formula the all-false Boolean vertex has energy at
    least `1`, and the energy stays at least `1` on EVERY three-coordinate subcube of the box through it.
    So no one-, two- or three-sparse move lowers the energy, the decoder never fires, and the sparse
    programme of Path PNP-1 / Path C-1 provably FAILS at the boundary — exactly the stall the §89 census
    measured with 86 to 91 percent of the coordinates pinned.  Together with §87 (which proves the sparse
    guarantee at interior points) this makes the programme's reach exact: interior yes, boundary no. -/
theorem flipTrap_boundary_trap (i j k : Fin 8) {r s t : ℝ}
    (hr : InBox r) (hs : InBox s) (ht : InBox t) :
    flipTrap.satisfiable ∧
    1 ≤ flipTrap.toSystem.totalEnergy
      (Function.update (Function.update (Function.update (fun _ => (-1 : ℝ)) i r) j s) k t) := by
  classical
  refine ⟨flipTrap_satisfiable, ?_⟩
  rw [← wEnergy_one]
  have hyk : ∀ (y : Fin 8 → ℝ) (l : Fin 8) (u : ℝ), l = k → (Function.update y k u) l = u := by
    intro y l u h; subst h; simp
  have hval : ∀ l : Fin 8,
      (Function.update (Function.update (Function.update (fun _ => (-1 : ℝ)) i r) j s) k t) l
        = if l = k then t else if l = j then s else if l = i then r else -1 := by
    intro l
    by_cases h3 : l = k
    · subst h3; simp
    · rw [Function.update_of_ne h3]
      by_cases h2 : l = j
      · subst h2; simp [h3]
      · rw [Function.update_of_ne h2]
        by_cases h1 : l = i
        · subst h1; simp [h2, h3]
        · rw [Function.update_of_ne h1]; simp [h1, h2, h3]
  refine wEnergy_ge_of_vertices flipTrap.toSystem (flipTrap.toSystem_distinct flipTrap_distinct)
    (fun _ => 1) 1 {i, j, k} _ (fun l => ?_) (fun l hl => ?_) (fun z hzv hzi => ?_)
  · rw [hval l]
    split_ifs
    · exact ht
    · exact hs
    · exact hr
    · exact ⟨by norm_num, by norm_num⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    obtain ⟨h1, h2, h3⟩ := hl
    rw [hval l]
    simp [h1, h2, h3]
  · -- every vertex agreeing with the point outside `{i, j, k}` has at most three `true`s
    set b : Fin 8 → Bool := fun l => decide (z l = 1) with hb
    have hzspin : z = spinOf b := by
      funext l
      rcases hzv l with h | h
      · simp [spinOf, hb, h]
      · have : ¬ (z l = (1 : ℝ)) := by rw [h]; norm_num
        simp [spinOf, hb, h]
    have hsub : trueSet b ⊆ {i, j, k} := by
      intro l hl
      have hz1 : z l = 1 := by
        have : b l = true := by simpa [trueSet] using hl
        simpa [hb] using this
      by_contra hcon
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcon
      obtain ⟨h1, h2, h3⟩ := hcon
      have hout : z l = (if l = k then t else if l = j then s else if l = i then r else -1) := by
        rw [hzi l (by simp [Finset.mem_insert, Finset.mem_singleton, h1, h2, h3]), hval l]
      rw [hz1] at hout
      simp [h1, h2, h3] at hout
      norm_num at hout
    have hcard : (trueSet b).card ≤ 3 := by
      calc (trueSet b).card ≤ ({i, j, k} : Finset (Fin 8)).card := Finset.card_le_card hsub
        _ ≤ 3 := by
            refine le_trans (Finset.card_insert_le _ _) ?_
            refine Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) ?_)
            simp
    have hnotsat : ¬ flipTrap.satBy b := by
      intro hsat
      have := flipTrap_solutions_far b hsat
      omega
    rw [wEnergy_one, hzspin]
    exact one_le_totalEnergy_spinOf_of_not_satBy flipTrap hnotsat

end
