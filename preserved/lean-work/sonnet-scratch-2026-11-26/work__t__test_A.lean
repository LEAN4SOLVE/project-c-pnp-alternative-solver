import PCBase
noncomputable section
open Real

/-! # §100  [Sonnet] THE WEIGHTED KEYSTONE IS FALSE TOO: `WeightedEscape c` is refuted for every `c > 0` (Q104 and the frontier row 1602).
`WeightedEscape c` asks, for EVERY instance and every interior point of energy ≥ 1/8, for SOME weights in `[1,4]` and SOME `≤ 3`-coordinate
box move whose weighted drop is ≥ `c`.  The witness is a satisfiable 22-clause, 45-variable formula: one clause `(x0 ∨ x1 ∨ x2)` violated
at the all-false vertex, and for each of its three variables seven private "support" clauses `(¬x_i ∨ y ∨ z)` with fresh `y, z`.  Flipping a
core variable repairs the one violated clause (gain at most `4`) but breaks at least five support clauses (loss at least `5`, since the
other two coordinates of a `≤ 3` move rescue at most two).  So at EVERY weight vector in `[1,4]^22` no `≤ 3`-coordinate vertex move lowers the
weighted energy; the box minimum principle (§95) carries that to the whole sub-box, and the sup-norm Lipschitz bound carries it to the
interior neighbourhood of the wall.  The cap `4` is what is refuted: with weights bounded by a constant, the loss can always be made larger. -/

/-- [Sonnet] natural numbers as variables of `Fin 45` (reduced mod 45, so the definition is kernel-computable). -/
def f45 (n : ℕ) : Fin 45 := ⟨n % 45, Nat.mod_lt _ (by norm_num)⟩

/-- [Sonnet] clause `0` is `(x0 ∨ x1 ∨ x2)`; clause `1 + 7 i + t` (`i < 3`, `t < 7`) is `(¬x_i ∨ y ∨ z)` with private `y, z`. -/
def wtClause (j : Fin 22) : Clause3 45 :=
  if j.val = 0 then (![f45 0, f45 1, f45 2], ![false, false, false])
  else (![f45 ((j.val - 1) / 7),
          f45 (3 + 14 * ((j.val - 1) / 7) + 2 * ((j.val - 1) % 7)),
          f45 (4 + 14 * ((j.val - 1) / 7) + 2 * ((j.val - 1) % 7))],
        ![true, false, false])

def weightTrap : Formula3 45 22 := wtClause

theorem weightTrap_distinct : weightTrap.Distinct := by
  have h : ∀ j : Fin 22, ∀ k l : Fin 3, (weightTrap j).1 k = (weightTrap j).1 l → k = l := by decide
  intro j k l hkl
  exact h j k l hkl

/-- [Sonnet] the all-false vertex violates exactly clause `0`. -/
theorem weightTrap_allFalse_holds :
    ¬ (weightTrap 0).holds (fun _ => false) ∧ ∀ m : Fin 22, m ≠ 0 → (weightTrap m).holds (fun _ => false) := by
  refine ⟨by decide, ?_⟩
  decide

/-- [Sonnet] the combinatorial core, one lemma per core variable `i`: from the all-false vertex, setting true the core variable `i`
together with any two other variables `u`, `v` leaves at least five of the 22 clauses violated (the seven support clauses of `i` lose at
most two rescuers). -/
theorem weightTrap_flip_cost_0 : ∀ (u v : Fin 45),
    5 ≤ (Finset.univ.filter fun m : Fin 22 =>
      ¬ (weightTrap m).holds (fun l => decide (l = f45 0 ∨ l = u ∨ l = v))).card := by
  decide +kernel

theorem weightTrap_flip_cost_1 : ∀ (u v : Fin 45),
    5 ≤ (Finset.univ.filter fun m : Fin 22 =>
      ¬ (weightTrap m).holds (fun l => decide (l = f45 1 ∨ l = u ∨ l = v))).card := by
  decide +kernel

theorem weightTrap_flip_cost_2 : ∀ (u v : Fin 45),
    5 ≤ (Finset.univ.filter fun m : Fin 22 =>
      ¬ (weightTrap m).holds (fun l => decide (l = f45 2 ∨ l = u ∨ l = v))).card := by
  decide +kernel

theorem weightTrap_flip_cost (i : Fin 3) (u v : Fin 45) :
    5 ≤ (Finset.univ.filter fun m : Fin 22 =>
      ¬ (weightTrap m).holds (fun l => decide (l = f45 i.val ∨ l = u ∨ l = v))).card := by
  fin_cases i
  · exact weightTrap_flip_cost_0 u v
  · exact weightTrap_flip_cost_1 u v
  · exact weightTrap_flip_cost_2 u v

theorem bool_eq_of_trueSet {n : ℕ} (b : Fin n → Bool) (i j k : Fin n)
    (h : trueSet b = {i, j, k}) : b = fun l => decide (l = i ∨ l = j ∨ l = k) := by
  funext l
  have h1 := Finset.ext_iff.1 h l
  simp only [trueSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton] at h1
  by_cases hb : b l = true
  · have := h1.1 hb
    simp [hb, this]
  · have hf : b l = false := by simpa using hb
    have : ¬ (l = i ∨ l = j ∨ l = k) := fun hh => hb (h1.2 hh)
    simp [hf, this]

theorem weightTrap_flip_cost_general (b : Fin 45 → Bool) (hb : (trueSet b).card ≤ 3) :
    ¬ (weightTrap 0).holds b ∨
      5 ≤ (Finset.univ.filter fun m : Fin 22 => ¬ (weightTrap m).holds b).card := by
  classical
  by_cases h0 : (weightTrap 0).holds b
  · right
    -- some core variable is true
    obtain ⟨k, hk⟩ := h0
    have hcore : ∃ i : Fin 3, b (f45 i.val) = true := by
      have hv : (weightTrap 0).1 k = f45 k.val := by fin_cases k <;> rfl
      refine ⟨k, ?_⟩
      have hp : (weightTrap 0).2 k = false := by fin_cases k <;> rfl
      rw [hv, hp] at hk
      simpa using hk
    obtain ⟨i, hi⟩ := hcore
    set S := trueSet b with hS
    have hiS : f45 i.val ∈ S := by simp [hS, trueSet, hi]
    have hcr : (S.erase (f45 i.val)).card ≤ 2 := by
      rw [Finset.card_erase_of_mem hiS]; omega
    have hex : ∃ u v : Fin 45, S = {f45 i.val, u, v} := by
      have hc : (S.erase (f45 i.val)).card = 0 ∨ (S.erase (f45 i.val)).card = 1 ∨
          (S.erase (f45 i.val)).card = 2 := by omega
      rcases hc with h | h | h
      · rw [Finset.card_eq_zero] at h
        refine ⟨f45 i.val, f45 i.val, ?_⟩
        have := Finset.insert_erase hiS
        rw [h] at this
        rw [← this]; simp
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
        refine ⟨a, a, ?_⟩
        have := Finset.insert_erase hiS
        rw [ha] at this
        rw [← this]; simp
      · obtain ⟨x, y, _, hxy⟩ := Finset.card_eq_two.1 h
        refine ⟨x, y, ?_⟩
        have := Finset.insert_erase hiS
        rw [hxy] at this
        rw [← this]
    obtain ⟨u, v, huv⟩ := hex
    have hbeq := bool_eq_of_trueSet b (f45 i.val) u v huv
    rw [hbeq]
    exact weightTrap_flip_cost i u v
  · left; exact h0

/-- [Sonnet] at every vertex of a `≤ 3`-flip sub-cube, EVERY weight vector in `[1,4]^22` gives weighted energy at least `a 0`,
the weighted energy of the all-false vertex. -/
theorem weightTrap_vertex_ge (a : Fin 22 → ℝ) (ha : ∀ m, 1 ≤ a m ∧ a m ≤ 4) (b : Fin 45 → Bool)
    (hb : (trueSet b).card ≤ 3) : a 0 ≤ weightTrap.toSystem.wEnergy a (spinOf b) := by
  classical
  unfold ClauseSystem.wEnergy
  simp_rw [clauseEnergy_spinOf_eq_ite]
  have hnn : ∀ m ∈ Finset.univ, 0 ≤ a m * (if (weightTrap m).holds b then (0:ℝ) else 1) := by
    intro m _
    have := (ha m).1
    split_ifs <;> linarith
  rcases weightTrap_flip_cost_general b hb with h0 | h5
  · have := Finset.single_le_sum hnn (Finset.mem_univ (0 : Fin 22))
    simp only [h0, if_false, mul_one] at this
    exact this
  · have hge : ∀ m ∈ Finset.univ, (if ¬ (weightTrap m).holds b then (1:ℝ) else 0)
        ≤ a m * (if (weightTrap m).holds b then (0:ℝ) else 1) := by
      intro m _
      have := (ha m).1
      by_cases hm : (weightTrap m).holds b <;> simp [hm] <;> linarith
    have hs := Finset.sum_le_sum hge
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at hs
    have h5' : (5:ℝ) ≤ ((Finset.univ.filter fun m : Fin 22 => ¬ (weightTrap m).holds b).card : ℝ) := by
      exact_mod_cast h5
    linarith [(ha 0).2]

theorem weightTrap_trap_general (a : Fin 22 → ℝ) (ha : ∀ m, 1 ≤ a m ∧ a m ≤ 4)
    (T : Finset (Fin 45)) (hT : T.card ≤ 3) (y : Fin 45 → ℝ)
    (hyB : ∀ l, InBox (y l)) (hoff : ∀ l, l ∉ T → y l = -1) :
    a 0 ≤ weightTrap.toSystem.wEnergy a y := by
  classical
  refine wEnergy_ge_of_vertices weightTrap.toSystem
    (weightTrap.toSystem_distinct weightTrap_distinct) a (a 0) T y hyB
    (fun l hl => Or.inr (hoff l hl)) (fun z hzv hzi => ?_)
  set b : Fin 45 → Bool := fun l => decide (z l = 1) with hb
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
  rw [hzspin]
  exact weightTrap_vertex_ge a ha b (le_trans (Finset.card_le_card hsub) hT)

/-- [Sonnet] the all-false vertex has weighted energy exactly `a 0` (only clause `0` is violated). -/
theorem weightTrap_wEnergy_vertex (a : Fin 22 → ℝ) :
    weightTrap.toSystem.wEnergy a (fun _ => (-1:ℝ)) = a 0 := by
  classical
  have hspin : (fun _ => (-1:ℝ)) = spinOf (fun _ : Fin 45 => false) := by
    funext l; simp [spinOf]
  rw [hspin]
  unfold ClauseSystem.wEnergy
  simp_rw [clauseEnergy_spinOf_eq_ite]
  rw [Finset.sum_eq_single (0 : Fin 22)]
  · simp [weightTrap_allFalse_holds.1]
  · intro m _ hm
    simp [weightTrap_allFalse_holds.2 m hm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- [Sonnet] EUREKA — THE WEIGHTED KEYSTONE IS FALSE.  For every `c > 0`, `WeightedEscape c` fails: on `weightTrap`, at the interior point
`-(1 - ε)` of energy `≥ 1/8`, for every weight vector in `[1,4]^22` no `≤ 3`-coordinate box move lowers the weighted energy by `c`. -/
theorem weightedEscape_false (c : ℝ) (hc : 0 < c) : ¬ WeightedEscape c := by
  intro H
  set ε : ℝ := min (1 / 48) (c / 270) with hεdef
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 48 := min_le_left _ _
  have hε2 : ε ≤ c / 270 := min_le_right _ _
  have hWF : weightTrap.toSystem.WellFormed := weightTrap.toSystem_wellFormed
  set x0 : Fin 45 → ℝ := fun _ => -(1 - ε) with hx0
  have hint : ∀ l, |x0 l| < 1 := by
    intro l; simp only [hx0]; rw [abs_neg, abs_of_pos (by linarith)]; linarith
  have hxB : ∀ l, InBox (x0 l) := fun l => ⟨by simp [hx0]; linarith, by simp [hx0]; linarith⟩
  have hvB : ∀ l : Fin 45, InBox ((fun _ => (-1:ℝ)) l) := fun l => ⟨by simp, by simp⟩
  have hdv : ∀ l, |x0 l - (fun _ => (-1:ℝ)) l| ≤ ε := by
    intro l; simp only [hx0]
    rw [show -(1 - ε) - -1 = ε by ring, abs_of_pos hε0]
  have hE : 1 / 8 ≤ weightTrap.toSystem.totalEnergy x0 := by
    have hL := totalEnergy_lipschitz_sup weightTrap.toSystem hWF hxB hvB hdv
    have h0 : weightTrap.toSystem.totalEnergy (fun _ => (-1:ℝ)) = 1 := by
      rw [← wEnergy_one, weightTrap_wEnergy_vertex]
    have hB := abs_le.mp hL
    push_cast at hB
    linarith [hB.1, hB.2]
  obtain ⟨a, ha, i, j, k, r, s, t, hr, hs, ht, hdrop⟩ := H 45 22 weightTrap x0 hint hE
  set x' := Function.update (Function.update (Function.update x0 i r) j s) k t with hx'
  set y' := Function.update (Function.update (Function.update (fun _ : Fin 45 => (-1:ℝ)) i r) j s) k t with hy'
  have hy'B : ∀ l, InBox (y' l) := by
    intro l
    by_cases h3 : l = k
    · subst h3; simpa [hy'] using ht
    · rw [hy', Function.update_of_ne h3]
      by_cases h2 : l = j
      · subst h2; simpa using hs
      · rw [Function.update_of_ne h2]
        by_cases h1 : l = i
        · subst h1; simpa using hr
        · rw [Function.update_of_ne h1]; exact ⟨by norm_num, by norm_num⟩
  have hx'B : ∀ l, InBox (x' l) := by
    intro l
    by_cases h3 : l = k
    · subst h3; simpa [hx'] using ht
    · rw [hx', Function.update_of_ne h3]
      by_cases h2 : l = j
      · subst h2; simpa using hs
      · rw [Function.update_of_ne h2]
        by_cases h1 : l = i
        · subst h1; simpa using hr
        · rw [Function.update_of_ne h1]; exact hxB l
  have hdiff : ∀ l, |x' l - y' l| ≤ ε := by
    intro l
    by_cases h3 : l = k
    · subst h3; simp [hx', hy', hε0.le]
    · rw [hx', hy', Function.update_of_ne h3, Function.update_of_ne h3]
      by_cases h2 : l = j
      · subst h2; simp [hε0.le]
      · rw [Function.update_of_ne h2, Function.update_of_ne h2]
        by_cases h1 : l = i
        · subst h1; simp [hε0.le]
        · rw [Function.update_of_ne h1, Function.update_of_ne h1]
          exact hdv l
  have haW : ∀ m, |a m| ≤ 4 := fun m => by
    rw [abs_of_nonneg (by linarith [(ha m).1])]; exact (ha m).2
  have hL1 := wEnergy_lipschitz_sup weightTrap.toSystem hWF hx'B hy'B (by norm_num : (0:ℝ) ≤ 4) hdiff haW
  have hL2 := wEnergy_lipschitz_sup weightTrap.toSystem hWF hxB hvB (by norm_num : (0:ℝ) ≤ 4) hdv haW
  have hT : ({i, j, k} : Finset (Fin 45)).card ≤ 3 := by
    refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
    exact le_trans (Finset.card_insert_le _ _) (by simp)
  have hoff : ∀ l, l ∉ ({i, j, k} : Finset (Fin 45)) → y' l = -1 := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    rw [hy', Function.update_of_ne hl.2.2, Function.update_of_ne hl.2.1, Function.update_of_ne hl.1]
  have hge := weightTrap_trap_general a ha {i, j, k} hT y' hy'B hoff
  have hv := weightTrap_wEnergy_vertex a
  have hA := abs_le.mp hL1
  have hB := abs_le.mp hL2
  norm_num at hA hB
  linarith [hA.1, hA.2, hB.1, hB.2]
