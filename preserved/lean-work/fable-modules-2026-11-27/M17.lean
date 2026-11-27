import M16

noncomputable section
open Classical

/-! ### from the vertex to the whole three-coordinate subcube, and into the interior -/

theorem capTrap_box_trap (G : ℕ) (B : ℝ) (hB1 : 1 ≤ B) (hBG : B ≤ (G : ℝ) - 1)
    (a : Fin (1 + 3 * (G + 1)) → ℝ) (ha1 : ∀ j, 1 ≤ a j) (haB : ∀ j, a j ≤ B)
    (i j k : Fin (3 + 2 * (G + 1))) {r s t : ℝ} (hr : InBox r) (hs : InBox s) (ht : InBox t) :
    (capTrap G).toSystem.wEnergy a (fun _ => (-1 : ℝ))
      ≤ (capTrap G).toSystem.wEnergy a
          (Function.update (Function.update (Function.update (fun _ => (-1 : ℝ)) i r) j s) k t) := by
  classical
  have hval : ∀ l,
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
  refine wEnergy_ge_of_vertices (capTrap G).toSystem
    ((capTrap G).toSystem_distinct (capTrap_distinct G)) a _ {i, j, k} _ (fun l => ?_)
    (fun l hl => ?_) (fun z hzv hzi => ?_)
  · rw [hval l]
    split_ifs
    · exact ht
    · exact hs
    · exact hr
    · exact ⟨by norm_num, by norm_num⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    obtain ⟨h1, h2, h3⟩ := hl
    rw [hval l]; simp [h1, h2, h3]
  · set b : Fin (3 + 2 * (G + 1)) → Bool := fun l => decide (z l = 1) with hb
    have hzspin : z = spinOf b := by
      funext l
      rcases hzv l with h | h
      · simp [spinOf, hb, h]
      · have hne : ¬ (z l = (1 : ℝ)) := by rw [h]; norm_num
        simp [spinOf, hb, h]
    have hsub : trueSet b ⊆ {i, j, k} := by
      intro l hl
      have hz1 : z l = 1 := by
        have hbt : b l = true := by simpa [trueSet] using hl
        simpa [hb] using hbt
      by_contra hcon
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcon
      obtain ⟨h1, h2, h3⟩ := hcon
      have hout : z l = -1 := by
        rw [hzi l (by simp [Finset.mem_insert, Finset.mem_singleton, h1, h2, h3]), hval l]
        simp [h1, h2, h3]
      rw [hz1] at hout; norm_num at hout
    have hcard : (trueSet b).card ≤ 3 := by
      calc (trueSet b).card ≤ ({i, j, k} : Finset (Fin (3 + 2 * (G + 1)))).card :=
            Finset.card_le_card hsub
        _ ≤ 3 := by
            refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
            exact le_trans (Finset.card_insert_le _ _) (by simp)
    rw [hzspin, ← spinOf_const_false]
    exact capTrap_weighted_vertex_trap G B hB1 hBG a ha1 haB b hcard

theorem capTrap_vertex_total_energy (G : ℕ) :
    (capTrap G).toSystem.totalEnergy (fun _ => (-1 : ℝ)) = 1 := by
  rw [← spinOf_const_false, ← wEnergy_one]
  rw [wEnergy_spinOf_eq_sum_viol, capTrap_viol_allFalse]
  simp

/-- [Fable] the unweighted energy at the interior point is still above the decoder threshold. -/
theorem capTrap_interior_energy_ge (G : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hLip : 3 / 2 * ((1 + 3 * (G + 1) : ℕ) : ℝ) * ε ≤ 7 / 8) :
    1 / 8 ≤ (capTrap G).toSystem.totalEnergy (fun _ => -(1 - ε)) := by
  have hWF : (capTrap G).toSystem.WellFormed := (capTrap G).toSystem_wellFormed
  have hxeB : ∀ l, InBox ((fun _ => -(1 - ε) : Fin (3 + 2 * (G + 1)) → ℝ) l) :=
    fun _ => ⟨by simp; linarith, by simp; linarith⟩
  have hx0B : ∀ l, InBox ((fun _ => (-1 : ℝ) : Fin (3 + 2 * (G + 1)) → ℝ) l) :=
    fun _ => ⟨by simp, by simp⟩
  have hdiff : ∀ l : Fin (3 + 2 * (G + 1)),
      |(fun _ => -(1 - ε) : Fin (3 + 2 * (G + 1)) → ℝ) l
        - (fun _ => (-1 : ℝ) : Fin (3 + 2 * (G + 1)) → ℝ) l| ≤ ε := by
    intro l; simp; rw [abs_of_nonneg (by linarith)]
  have hL := totalEnergy_lipschitz_sup (capTrap G).toSystem hWF hxeB hx0B hdiff
  have h0 := capTrap_vertex_total_energy G
  have hA := abs_le.mp hL
  linarith [hA.1, hA.2]

/-- [Fable] and the best bounded-weight three-coordinate gain there is at most `2·B·(3/2)·M·ε`. -/
theorem capTrap_interior_weighted_drop_le (G : ℕ) (B : ℝ) (hB1 : 1 ≤ B) (hBG : B ≤ (G : ℝ) - 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (a : Fin (1 + 3 * (G + 1)) → ℝ) (ha1 : ∀ j, 1 ≤ a j) (haB : ∀ j, a j ≤ B)
    (i j k : Fin (3 + 2 * (G + 1))) {r s t : ℝ} (hr : InBox r) (hs : InBox s) (ht : InBox t) :
    (capTrap G).toSystem.wEnergy a (fun _ => -(1 - ε))
        - (capTrap G).toSystem.wEnergy a
            (Function.update (Function.update (Function.update (fun _ => -(1 - ε)) i r) j s) k t)
      ≤ 2 * B * (3 / 2 * ((1 + 3 * (G + 1) : ℕ) : ℝ)) * ε := by
  classical
  have hWF : (capTrap G).toSystem.WellFormed := (capTrap G).toSystem_wellFormed
  have hB0 : (0 : ℝ) ≤ B := by linarith
  have haAbs : ∀ q, |a q| ≤ B := by
    intro q; rw [abs_le]; exact ⟨by linarith [ha1 q], haB q⟩
  have hxeB : ∀ l, InBox ((fun _ => -(1 - ε) : Fin (3 + 2 * (G + 1)) → ℝ) l) :=
    fun _ => ⟨by simp; linarith, by simp; linarith⟩
  have hx0B : ∀ l, InBox ((fun _ => (-1 : ℝ) : Fin (3 + 2 * (G + 1)) → ℝ) l) :=
    fun _ => ⟨by simp, by simp⟩
  have hupd : ∀ (z : Fin (3 + 2 * (G + 1)) → ℝ), (∀ l, InBox (z l)) →
      ∀ l, InBox (Function.update (Function.update (Function.update z i r) j s) k t l) :=
    fun z hz => inBox_update_three hz hr hs ht
  have hdiff : ∀ l : Fin (3 + 2 * (G + 1)),
      |(fun _ => -(1 - ε) : Fin (3 + 2 * (G + 1)) → ℝ) l
        - (fun _ => (-1 : ℝ) : Fin (3 + 2 * (G + 1)) → ℝ) l| ≤ ε := by
    intro l; simp; rw [abs_of_nonneg (by linarith)]
  have hdiffu : ∀ l : Fin (3 + 2 * (G + 1)),
      |Function.update (Function.update (Function.update
            (fun _ => -(1 - ε) : Fin (3 + 2 * (G + 1)) → ℝ) i r) j s) k t l
        - Function.update (Function.update (Function.update
            (fun _ => (-1 : ℝ) : Fin (3 + 2 * (G + 1)) → ℝ) i r) j s) k t l| ≤ ε := by
    intro l
    by_cases h3 : l = k
    · subst h3; simp; positivity
    · rw [Function.update_of_ne h3, Function.update_of_ne h3]
      by_cases h2 : l = j
      · subst h2; simp; positivity
      · rw [Function.update_of_ne h2, Function.update_of_ne h2]
        by_cases h1 : l = i
        · subst h1; simp; positivity
        · rw [Function.update_of_ne h1, Function.update_of_ne h1]; exact hdiff l
  have hL1 := wEnergy_lipschitz_sup (capTrap G).toSystem hWF hxeB hx0B hB0 hdiff haAbs
  have hL2 := wEnergy_lipschitz_sup (capTrap G).toSystem hWF (hupd _ hxeB) (hupd _ hx0B) hB0
      hdiffu haAbs
  have hbox := capTrap_box_trap G B hB1 hBG a ha1 haB i j k hr hs ht
  have hA := abs_le.mp hL1
  have hC := abs_le.mp hL2
  linarith [hA.1, hA.2, hC.1, hC.2]

/-! ### the general weighted Keystone, at an arbitrary cap -/

/-- [Fable] the weighted Keystone at cap `B`: a size-independent drop `c` for at-most-three-coordinate
    box moves, where the algorithm may choose any clause weights in `[1, B]` at the point it stands on.
    `WeightedEscape c` of §98 is the case `B = 4`. -/
def WeightedEscapeCap (B c : ℝ) : Prop :=
  ∀ (n m : ℕ) (F : Formula3 n m) (x : Fin n → ℝ), (∀ i, |x i| < 1) →
    1 / 8 ≤ F.toSystem.totalEnergy x →
      ∃ a : Fin m → ℝ, (∀ j, 1 ≤ a j ∧ a j ≤ B) ∧
        ∃ (i j k : Fin n) (r s t : ℝ), InBox r ∧ InBox s ∧ InBox t ∧
          F.toSystem.wEnergy a (Function.update (Function.update (Function.update x i r) j s) k t)
            ≤ F.toSystem.wEnergy a x - c

/-- [Fable] the distance to the wall that makes both estimates work. -/
theorem exists_eps_for_cap (B c L : ℝ) (hB : 1 ≤ B) (hc : 0 < c) (hL : 6 ≤ L) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ L * ε ≤ 7 / 8 ∧ 2 * B * L * ε < c := by
  have hL0 : 0 < L := by linarith
  have hB0 : 0 < B := by linarith
  refine ⟨min (7 / (8 * L)) (c / (4 * B * L)), lt_min (by positivity) (by positivity), ?_, ?_, ?_⟩
  · have hA : L * min (7 / (8 * L)) (c / (4 * B * L)) ≤ 7 / 8 := by
      calc L * min (7 / (8 * L)) (c / (4 * B * L))
          ≤ L * (7 / (8 * L)) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (le_of_lt hL0)
        _ = 7 / 8 := by field_simp
    have h0 : 0 < min (7 / (8 * L)) (c / (4 * B * L)) := lt_min (by positivity) (by positivity)
    nlinarith
  · calc L * min (7 / (8 * L)) (c / (4 * B * L))
        ≤ L * (7 / (8 * L)) := mul_le_mul_of_nonneg_left (min_le_left _ _) (le_of_lt hL0)
      _ = 7 / 8 := by field_simp
  · have hpos : (0 : ℝ) ≤ 2 * B * L := by positivity
    calc 2 * B * L * min (7 / (8 * L)) (c / (4 * B * L))
        ≤ 2 * B * L * (c / (4 * B * L)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hpos
      _ = c / 2 := by field_simp; ring
      _ < c := by linarith

/-- [Fable] EUREKA XXIX — THE WEIGHTED KEYSTONE IS FALSE AT EVERY CAP AND EVERY DROP.  For every weight
    cap `B ≥ 1` and every `c > 0` there is a satisfiable instance and a strictly interior point of
    energy at least `1/8` at which NO choice of clause weights in `[1, B]` lets an
    at-most-three-coordinate box move gain `c`.  The `[1,4]` case (§98, and Sonnet's independent
    `weightTrap`) is `B = 4`; the cap may be any constant whatever, so bounded clause weights are not an
    escape.  The instance has `3 + 2(G+1)` variables with `G = ⌈B⌉ + 1`, so the cap is refuted whenever
    it stays below about a third of the clause count — see `capTrap_weights_buy_nothing` for what
    happens when the weights are allowed to grow instead. -/
theorem weightedEscape_cap_false (B c : ℝ) (hB : 1 ≤ B) (hc : 0 < c) : ¬ WeightedEscapeCap B c := by
  intro H
  classical
  obtain ⟨G, hBG⟩ : ∃ G : ℕ, B ≤ (G : ℝ) - 1 := by
    refine ⟨⌈B⌉₊ + 1, ?_⟩
    have h1 : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil B
    have h2 : ((⌈B⌉₊ + 1 : ℕ) : ℝ) = (⌈B⌉₊ : ℝ) + 1 := by push_cast; ring
    rw [h2]; linarith
  have hM4 : (4 : ℝ) ≤ ((1 + 3 * (G + 1) : ℕ) : ℝ) := by
    have h : 4 ≤ 1 + 3 * (G + 1) := by omega
    exact_mod_cast h
  have hL6 : (6 : ℝ) ≤ 3 / 2 * ((1 + 3 * (G + 1) : ℕ) : ℝ) := by linarith
  obtain ⟨ε, hε0, hεhalf, hεL, hεc⟩ := exists_eps_for_cap B c _ hB hc hL6
  have hε1' : ε ≤ 1 := by linarith
  have hint : ∀ l : Fin (3 + 2 * (G + 1)),
      |(fun _ => -(1 - ε) : Fin (3 + 2 * (G + 1)) → ℝ) l| < 1 := by
    intro l
    have h1 : (-(1 - ε) : ℝ) < 0 := by linarith
    rw [abs_of_neg h1]; linarith
  have hLip : 3 / 2 * ((1 + 3 * (G + 1) : ℕ) : ℝ) * ε ≤ 7 / 8 := hεL
  have hE : 1 / 8 ≤ (capTrap G).toSystem.totalEnergy (fun _ => -(1 - ε)) :=
    capTrap_interior_energy_ge G hε0 hε1' hLip
  obtain ⟨a, ha, i, j, k, r, s, t, hr, hs, ht, hdrop⟩ :=
    H (3 + 2 * (G + 1)) (1 + 3 * (G + 1)) (capTrap G) (fun _ => -(1 - ε)) hint hE
  have hsmall := capTrap_interior_weighted_drop_le G B hB hBG hε0 hε1' a (fun q => (ha q).1)
    (fun q => (ha q).2) i j k hr hs ht
  linarith

/-! ### the weighted energy of a disjoint copy family (answering Sonnet's request) -/

/-- [Fable] weighted energy over an arbitrary index type. -/
def GenClauseSystem.wEnergy {V C : Type*} [Fintype C] (S : GenClauseSystem V C) (a : C → ℝ)
    (x : V → ℝ) : ℝ := ∑ c, a c * S.clauseEnergy x c

/-- [Fable] the weighted energy of `k` copies splits over the copies, with each copy carrying its own
    weight vector — the weighted analogue of `copies_totalEnergy`, which is what a per-copy clause
    weighting needs in order to be stated cleanly. -/
theorem GenClauseSystem.copies_wEnergy {V C : Type*} [Fintype C] (S : GenClauseSystem V C) (k : ℕ)
    (a : Fin k × C → ℝ) (x : Fin k × V → ℝ) :
    (S.copies k).wEnergy a x
      = ∑ p : Fin k, S.wEnergy (fun c => a (p, c)) (fun i => x (p, i)) := by
  unfold GenClauseSystem.wEnergy
  rw [Fintype.sum_prod_type]
  rfl

/-! ### two small matters closed in passing -/

/-- [Fable] the box as a set. -/
def boxSet (N : ℕ) : Set (Fin N → ℝ) := {x | ∀ i, InBox (x i)}

theorem boxSet_eq_pi (N : ℕ) :
    boxSet N = Set.univ.pi (fun _ : Fin N => Set.Icc (-1 : ℝ) 1) := by
  ext x
  simp only [boxSet, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc, InBox]

/-- [Fable] ASI Sheet 003 claim 082, made a theorem: the box is convex (hence connected and
    contractible), compact, and contains the origin. -/
theorem boxSet_convex_compact_zero (N : ℕ) :
    Convex ℝ (boxSet N) ∧ IsCompact (boxSet N) ∧ IsPreconnected (boxSet N)
      ∧ (fun _ => (0 : ℝ)) ∈ boxSet N := by
  refine ⟨?_, ?_, ?_, fun _ => ⟨by norm_num, by norm_num⟩⟩
  · rw [boxSet_eq_pi]; exact convex_pi fun _ _ => convex_Icc _ _
  · rw [boxSet_eq_pi]; exact isCompact_univ_pi fun _ => isCompact_Icc
  · refine Convex.isPreconnected ?_
    rw [boxSet_eq_pi]; exact convex_pi fun _ _ => convex_Icc _ _

/-- [Fable] the variables a clause system actually reads. -/
def usedVars {N M : ℕ} (S : ClauseSystem N M) : Finset (Fin N) :=
  Finset.univ.image fun p : Fin M × Fin 3 => S.v p.1 p.2

/-- [Fable] ASI B-125, made a theorem: three literal slots per clause read at most `3M` variables. -/
theorem usedVars_card_le {N M : ℕ} (S : ClauseSystem N M) : (usedVars S).card ≤ 3 * M := by
  calc (usedVars S).card ≤ (Finset.univ : Finset (Fin M × Fin 3)).card := Finset.card_image_le
    _ = 3 * M := by simp [mul_comm]

/-! ### and what UNBOUNDED weights buy: a weighted drop paid for by an unweighted RISE -/

/-- [Fable] the one-flip repair of the violated clause. -/
def capRepair (G : ℕ) : Fin (3 + 2 * (G + 1)) → Bool := fun v => decide ((v : ℕ) = 0)

theorem totalEnergy_spinOf_eq_violCard {n m : ℕ} (F : Formula3 n m) (b : Fin n → Bool) :
    F.toSystem.totalEnergy (spinOf b) = ((violSet F b).card : ℝ) := by
  rw [← wEnergy_one, wEnergy_spinOf_eq_sum_viol]; simp

theorem capX_val (G : ℕ) (j : Fin 3) :
    ((capX G j : Fin (3 + 2 * (G + 1))) : ℕ) = (j : ℕ) := rfl

theorem capA_val (G : ℕ) (i : Fin (G + 1)) :
    ((capA G i : Fin (3 + 2 * (G + 1))) : ℕ) = 3 + 2 * (i : ℕ) := rfl

theorem capB_val (G : ℕ) (i : Fin (G + 1)) :
    ((capB G i : Fin (3 + 2 * (G + 1))) : ℕ) = 4 + 2 * (i : ℕ) := rfl

theorem capGuard_val (G : ℕ) (j : Fin 3) (i : Fin (G + 1)) :
    ((capGuard G j i : Fin (1 + 3 * (G + 1))) : ℕ) = 1 + 3 * (i : ℕ) + (j : ℕ) := rfl

theorem capRepair_x0 (G : ℕ) : capRepair G (capX G 0) = true := by
  have h : ((capX G 0 : Fin (3 + 2 * (G + 1))) : ℕ) = 0 := rfl
  simp [capRepair, h]

theorem capRepair_x1 (G : ℕ) : capRepair G (capX G 1) = false := by
  have h : ((capX G 1 : Fin (3 + 2 * (G + 1))) : ℕ) = 1 := rfl
  simp [capRepair, h]

theorem capRepair_x2 (G : ℕ) : capRepair G (capX G 2) = false := by
  have h : ((capX G 2 : Fin (3 + 2 * (G + 1))) : ℕ) = 2 := rfl
  simp [capRepair, h]

theorem capRepair_a (G : ℕ) (i : Fin (G + 1)) : capRepair G (capA G i) = false := by
  have h : ¬ ((capA G i : Fin (3 + 2 * (G + 1))) : ℕ) = 0 := by rw [capA_val]; omega
  simp [capRepair, h]

theorem capRepair_b (G : ℕ) (i : Fin (G + 1)) : capRepair G (capB G i) = false := by
  have h : ¬ ((capB G i : Fin (3 + 2 * (G + 1))) : ℕ) = 0 := by rw [capB_val]; omega
  simp [capRepair, h]

theorem capGuard_ne_zero (G : ℕ) (j : Fin 3) (i : Fin (G + 1)) : capGuard G j i ≠ 0 := by
  intro h
  have h2 : ((capGuard G j i : Fin (1 + 3 * (G + 1))) : ℕ) = ((0 : Fin (1 + 3 * (G + 1))) : ℕ) := by
    rw [h]
  rw [capGuard_val] at h2
  have h3 : ((0 : Fin (1 + 3 * (G + 1))) : ℕ) = 0 := rfl
  omega

theorem capGuard_injective (G : ℕ) (j : Fin 3) : Function.Injective (capGuard G j) := by
  intro i i' h
  have hi := i.isLt
  have hi' := i'.isLt
  have h2 : ((capGuard G j i : Fin (1 + 3 * (G + 1))) : ℕ)
      = ((capGuard G j i' : Fin (1 + 3 * (G + 1))) : ℕ) := by rw [h]
  rw [capGuard_val, capGuard_val] at h2
  exact Fin.ext (by omega)

theorem capRepair_violSet (G : ℕ) :
    violSet (capTrap G) (capRepair G) = Finset.univ.image (capGuard G 0) := by
  apply Finset.ext
  intro q
  simp only [violSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro h
    by_cases h0 : (q : ℕ) = 0
    · exact absurd ⟨0, by simp [capTrap, h0, capRepair_x0]⟩ h
    · have hq := q.isLt
      have hj : ((q : ℕ) - 1) % 3 = 0 := by
        by_contra hj
        have h3 : ((q : ℕ) - 1) % 3 < 3 := by omega
        refine h ⟨0, ?_⟩
        simp only [capTrap, h0, ite_false, Matrix.cons_val_zero]
        have hx : capRepair G (capX G ⟨((q : ℕ) - 1) % 3, by omega⟩) = false := by
          have hv : ¬ ((capX G ⟨((q : ℕ) - 1) % 3, by omega⟩ :
              Fin (3 + 2 * (G + 1))) : ℕ) = 0 := by rw [capX_val]; exact hj
          simp [capRepair, hv]
        rw [hx]; simp
      refine ⟨⟨((q : ℕ) - 1) / 3, by omega⟩, ?_⟩
      refine Fin.ext ?_
      rw [capGuard_val]
      show 1 + 3 * (((q : ℕ) - 1) / 3) + 0 = (q : ℕ)
      omega
  · rintro ⟨i, rfl⟩
    intro hcon
    obtain ⟨k, hk⟩ := hcon
    rw [capTrap_guard] at hk
    fin_cases k <;> simp_all [capRepair_x0, capRepair_a, capRepair_b]

theorem capRepair_viol_card (G : ℕ) : (violSet (capTrap G) (capRepair G)).card = G + 1 := by
  rw [capRepair_violSet, Finset.card_image_of_injective _ (capGuard_injective G 0),
    Finset.card_univ, Fintype.card_fin]

/-- [Fable] EUREKA XXX — WHAT UNBOUNDED WEIGHTS BUY, AND WHAT THEY COST.  With no cap the weighted
    escape is available at once: charge the one violated clause `W > G+1` and a SINGLE flip lowers the
    weighted energy by `W - (G+1)`, as large as one likes.  But the same flip RAISES the unweighted
    energy from `1` to `G+1`, and the decoder threshold is on the unweighted energy.  So the weighted
    route either keeps its weights bounded, in which case it cannot descend at all (EUREKA XXIX), or
    lets them grow, in which case its descent is bought by moving the instance AWAY from the quantity
    whose sublevel set certifies a solution.  That is the whole of the weighted programme. -/
theorem capTrap_weights_buy_nothing (G : ℕ) (hG : 1 ≤ G) (W : ℝ) (hW : (G : ℝ) + 1 < W) :
    (capTrap G).toSystem.wEnergy (fun q => if q = 0 then W else 1) (spinOf (capRepair G))
        < (capTrap G).toSystem.wEnergy (fun q => if q = 0 then W else 1)
            (spinOf (fun _ => false))
      ∧ (capTrap G).toSystem.totalEnergy (spinOf (fun _ => false))
          < (capTrap G).toSystem.totalEnergy (spinOf (capRepair G))
      ∧ (capTrap G).toSystem.totalEnergy (spinOf (capRepair G)) = (G : ℝ) + 1 := by
  classical
  have hG1 : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG
  have hstart : (capTrap G).toSystem.wEnergy (fun q => if q = 0 then W else 1)
      (spinOf (fun _ => false)) = W := by
    rw [wEnergy_spinOf_eq_sum_viol, capTrap_viol_allFalse]; simp
  have hrep : (capTrap G).toSystem.wEnergy (fun q => if q = 0 then W else 1)
      (spinOf (capRepair G)) = (G : ℝ) + 1 := by
    rw [wEnergy_spinOf_eq_sum_viol]
    have hall : ∀ q ∈ violSet (capTrap G) (capRepair G),
        (if q = 0 then W else (1 : ℝ)) = 1 := by
      intro q hq
      rw [capRepair_violSet] at hq
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hq
      simp [capGuard_ne_zero G 0 i]
    rw [Finset.sum_congr rfl hall, Finset.sum_const, capRepair_viol_card]
    simp
  have he0 : (capTrap G).toSystem.totalEnergy (spinOf (fun _ => false)) = 1 := by
    rw [totalEnergy_spinOf_eq_violCard, capTrap_viol_allFalse]; simp
  have he1 : (capTrap G).toSystem.totalEnergy (spinOf (capRepair G)) = (G : ℝ) + 1 := by
    rw [totalEnergy_spinOf_eq_violCard, capRepair_viol_card]; push_cast; ring
  refine ⟨by rw [hstart, hrep]; linarith, by rw [he0, he1]; linarith, he1⟩

end
