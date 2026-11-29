import ProjectC

-- Standalone against GitLab base 45b37f8078c8f7e9a1aedf986a999740d8aeb30e.
noncomputable section

/-! # §124 [Codex] Linear escape radius at occurrence degree three. -/

/-- Three variables per level. Each true parent requires one of two children on the next level. -/
def layerVar (d : ℕ) (l : Fin (d+1)) (j : Fin 3) : Fin (3*(d+1)) :=
  ⟨3*l.val+j.val, by have := l.isLt; have := j.isLt; omega⟩

def layerTrap (d : ℕ) : Formula3 (3*(d+1)) (1+3*d) := fun q =>
  if h : q.val = 0 then (fun j => layerVar d 0 j, fun _ => false)
  else
    have hq := q.isLt
    let l : Fin d := ⟨(q.val-1)/3, by omega⟩
    let j : Fin 3 := ⟨(q.val-1)%3, by omega⟩
    (![layerVar d l.castSucc j, layerVar d l.succ j,
        layerVar d l.succ ⟨(j.val+1)%3, by omega⟩], ![true,false,false])

theorem layerTrap_distinct (d : ℕ) : (layerTrap d).Distinct := by
  intro q i j hEq
  by_cases h : q.val = 0
  · simpa [layerTrap, h, layerVar, Fin.ext_iff] using hEq
  · have hq := q.isLt
    simp only [layerTrap, dite_eq_right h] at hEq
    have hv := congrArg Fin.val hEq
    fin_cases i <;> fin_cases j <;> simp [layerVar] at hv ⊢ <;> omega

/-- A variable appears in at most one outgoing guard and at most two incoming guards.
In level zero the initial clause takes the place of the incoming guards. -/
theorem layerTrap_degree (d : ℕ) (v : Fin (3*(d+1))) : ((layerTrap d).occurrences v).card ≤ 3 := by
  classical
  let slot (q : Fin (1+3*d)) : Fin 3 :=
    if q.val = v.val+1 then 0 else if q.val = 0 ∨ q.val+2 = v.val then 1 else 2
  have classify (q : Fin (1+3*d)) (hq : q ∈ (layerTrap d).occurrences v) :
      (q.val = v.val+1) ∨ (q.val = 0 ∧ v.val < 3) ∨
      (q.val > 0 ∧ q.val+2 = v.val) ∨
      (q.val > 0 ∧ q.val ≠ v.val+1 ∧ q.val+2 ≠ v.val ∧
        (q.val-1)/3+1 = v.val/3 ∧ ((q.val-1)%3+1)%3 = v.val%3) := by
    obtain ⟨k, _, hk⟩ := (Finset.mem_image.mp (Finset.mem_filter.mp hq).2)
    have he := congrArg Fin.val hk
    by_cases h : q.val = 0
    · simp [layerTrap,h,layerVar] at he
      have := k.isLt
      omega
    · fin_cases k <;> simp [layerTrap,h,layerVar] at he <;> omega
  have inj : ∀ q ∈ (layerTrap d).occurrences v, ∀ q' ∈ (layerTrap d).occurrences v,
      slot q = slot q' → q = q' := by
    intro q hq q' hq' he
    have a := classify q hq
    have b := classify q' hq'
    apply Fin.ext
    simp only [slot] at he
    split_ifs at he <;> norm_num at he <;> omega
  simpa using Finset.card_le_card_of_injOn (t := Finset.univ) slot (by simp) inj

theorem layerTrap_live (d : ℕ) (a : Fin (3*(d+1)) → Bool) (hs : (layerTrap d).satBy a) :
    ∀ l : Fin (d+1), ∃ j, a (layerVar d l j) = true := by
  intro l
  induction l using Fin.induction with
  | zero =>
    obtain ⟨k,h⟩ := hs 0
    exact ⟨k, by simpa [layerTrap] using h⟩
  | succ l ih =>
    obtain ⟨j,hj⟩ := ih
    let q : Fin (1+3*d) := ⟨1+3*l.val+j.val, by have := l.isLt; have := j.isLt; omega⟩
    obtain ⟨k,hk⟩ := hs q
    have hjlt := j.isLt
    have hn : q.val ≠ 0 := by simp [q]
    have hl : (q.val-1)/3 = l.val := by dsimp [q]; omega
    have hc : (q.val-1)%3 = j.val := by dsimp [q]; omega
    fin_cases k
    · simp [layerTrap,hn,hl,hc,hj] at hk
    · exact ⟨j, by simpa [layerTrap,hn,hl,hc] using hk⟩
    · exact ⟨⟨(j.val+1)%3, by omega⟩, by simpa [layerTrap,hn,hl,hc] using hk⟩

theorem layerTrap_solution_weight (d : ℕ) (a : Fin (3*(d+1)) → Bool) (hs : (layerTrap d).satBy a) :
    d+1 ≤ (trueSet a).card := by
  classical
  choose col hc using layerTrap_live d a hs
  let f := fun l => layerVar d l (col l)
  have hinj : Function.Injective f := by
    intro x y h
    have he := congrArg Fin.val h
    have := (col x).isLt
    have := (col y).isLt
    simp only [f, layerVar] at he
    exact Fin.ext (by omega)
  have sub : Finset.univ.image f ⊆ trueSet a := by
    intro x hx
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hx
    simpa [trueSet, f] using hc l
  simpa [Finset.card_image_of_injective _ hinj] using Finset.card_le_card sub

def layerWitness (d : ℕ) (v : Fin (3*(d+1))) : Bool := decide (v.val % 3 = 0)

theorem layerTrap_witness (d : ℕ) : (layerTrap d).satBy (layerWitness d) := by
  intro q
  by_cases h : q.val = 0
  · exact ⟨0, by simp [layerTrap,h,layerWitness,layerVar]⟩
  · by_cases j : (q.val-1)%3 = 0
    · exact ⟨1, by simp [layerTrap,h,layerWitness,layerVar,j]⟩
    · exact ⟨0, by simp [layerTrap,h,layerWitness,layerVar,j]⟩

theorem layerWitness_card (d : ℕ) : (trueSet (layerWitness d)).card = d+1 := by
  let f := fun l : Fin (d+1) => layerVar d l 0
  have hi : Function.Injective f := by
    intro x y h
    have := congrArg Fin.val h
    simp [f,layerVar] at this
    exact Fin.ext (by omega)
  have he : trueSet (layerWitness d) = Finset.univ.image f := by
    ext v
    simp only [trueSet, layerWitness, Finset.mem_filter, Finset.mem_univ, true_and,
      decide_eq_true_eq, Finset.mem_image]
    constructor
    · intro h
      have := v.isLt
      exact ⟨⟨v.val/3, by omega⟩, Fin.ext (by simp [f,layerVar]; omega)⟩
    · rintro ⟨l, rfl⟩
      simp [f,layerVar]
  rw [he, Finset.card_image_of_injective _ hi]
  simp

theorem layerTrap_origin_viol (d : ℕ) : violSet (layerTrap d) (fun _ => false) = {0} := by
  ext q
  simp only [violSet, Finset.mem_filter, Finset.mem_univ,true_and,Finset.mem_singleton]
  by_cases h : q.val = 0
  · have he : q = 0 := Fin.ext h
    simp [he,layerTrap,Clause3.holds]
  · have hq : q ≠ 0 := fun e => h (congrArg Fin.val e)
    simp only [hq, iff_false, not_not]
    exact ⟨0, by simp [layerTrap,h]⟩

/-- Prepare the first lane from the last level backwards. -/
def layerSuffix (d start : ℕ) (v : Fin (3*(d+1))) : Bool :=
  decide (v.val % 3 = 0 ∧ start ≤ v.val/3)

theorem layerSuffix_endpoints (d : ℕ) :
    layerSuffix d (d+1) = (fun _ => false) ∧ layerSuffix d 0 = layerWitness d := by
  constructor <;> funext v
  · have := v.isLt
    simp [layerSuffix]; omega
  · simp [layerSuffix,layerWitness]

theorem layerSuffix_one_flip (d : ℕ) (l : Fin (d+1)) :
    layerSuffix d l.val = Function.update (layerSuffix d (l.val+1)) (layerVar d l 0) true := by
  funext v
  by_cases hv : v = layerVar d l 0
  · subst v
    simp [layerSuffix,layerVar]
  · rw [Function.update_of_ne hv]
    have hn : v.val ≠ 3*l.val := by
      intro h
      apply hv
      exact Fin.ext (by simpa [layerVar] using h)
    simp only [layerSuffix, decide_eq_decide]
    omega

/-- The explicit path has exactly one violation at every intermediate stage. -/
theorem layerSuffix_viol (d start : ℕ) :
    violSet (layerTrap d) (layerSuffix d start) = if start = 0 then ∅ else {0} := by
  classical
  by_cases hs : start = 0
  · subst start
    rw [ite_eq_left rfl, (layerSuffix_endpoints d).2]
    ext q
    simp [violSet, layerTrap_witness d q]
  · rw [ite_eq_right hs]
    ext q
    simp only [violSet,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    by_cases h : q.val = 0
    · have hq : q = 0 := Fin.ext h
      subst q
      simp [layerTrap,Clause3.holds,layerSuffix,layerVar,hs,Fin.exists_fin_succ]
    · have hq : q ≠ 0 := fun e => h (congrArg Fin.val e)
      simp only [hq, iff_false, not_not]
      by_cases hparent : (q.val-1)%3 = 0 ∧ start ≤ (q.val-1)/3
      · refine ⟨1,?_⟩
        simp [layerTrap,h,layerSuffix,layerVar,hparent.1] <;> omega
      · refine ⟨0,?_⟩
        simp [layerTrap,h,layerSuffix,layerVar] <;> omega

/-- Strict vertex improvements have an integer gap. -/
theorem vertex_drop_at_least_one {n m : ℕ} (F : Formula3 n m) (a b : Fin n → Bool)
    (h : F.toSystem.totalEnergy (spinOf a) < F.toSystem.totalEnergy (spinOf b)) :
    F.toSystem.totalEnergy (spinOf a) + 1 ≤ F.toSystem.totalEnergy (spinOf b) := by
  simp only [totalEnergy_spinOf_eq_violCard] at *
  exact_mod_cast Nat.succ_le_of_lt (show (violSet F a).card < (violSet F b).card by exact_mod_cast h)

/-- A run of strict vertex improvements can take at most m steps. -/
theorem vertex_descent_length_le {n m : ℕ} (F : Formula3 n m) (a : ℕ → Fin n → Bool) (t : ℕ)
    (h : ∀ k < t, F.toSystem.totalEnergy (spinOf (a (k+1))) < F.toSystem.totalEnergy (spinOf (a k))) :
    t ≤ m := by
  have aux : ∀ k ≤ t, (violSet F (a k)).card + k ≤ (violSet F (a 0)).card := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have hh := h k (by omega)
      simp only [totalEnergy_spinOf_eq_violCard, Nat.cast_lt] at hh
      have := ih (by omega)
      omega
  have hc := aux t (le_refl t)
  have hmax := Finset.card_le_univ (violSet F (a 0))
  simp only [Fintype.card_fin] at hmax
  omega

theorem vertex_subunit_iff_satBy {n m : ℕ} (F : Formula3 n m) (a : Fin n → Bool) :
    F.toSystem.totalEnergy (spinOf a) < 1 ↔ F.satBy a := by
  rw [totalEnergy_spinOf_eq_violCard]
  constructor
  · intro h j
    by_contra bad
    have hm : j ∈ violSet F a := by simpa [violSet] using bad
    have hp := Finset.card_pos.mpr ⟨j,hm⟩
    exact_mod_cast (show ¬ (violSet F a).card < 1 by omega) (by exact_mod_cast h)
  · intro h
    have he : violSet F a = ∅ := by
      ext j
      simp [violSet,h j]
    simp [he]

/-- On a face through a spin vertex, a subunit box point exists iff some satisfying
vertex lies on the same face. The budget counts coordinates allowed to change. -/
theorem sparse_box_subunit_iff {n m : ℕ} (F : Formula3 n m) (hD : F.Distinct)
    (a : Fin n → Bool) (r : ℕ) :
    (∃ (T : Finset (Fin n)) (x : Fin n → ℝ), T.card ≤ r ∧ (∀ i, InBox (x i)) ∧
      (∀ i ∉ T, x i = spinOf a i) ∧ F.toSystem.totalEnergy x < 1) ↔
    ∃ b, F.satBy b ∧ hammingLe a b r := by
  classical
  constructor
  · rintro ⟨T,x,hr,hbox,hpin,hlow⟩
    by_contra hno
    apply (not_le.mpr hlow)
    rw [← wEnergy_one]
    apply wEnergy_ge_of_vertices _ (F.toSystem_distinct hD) _ _ T _ hbox
    · intro i hi
      rw [hpin i hi]
      simp only [spinOf]
      split <;> simp
    · intro z hz hfix
      let b i := decide (z i = 1)
      have hspin : spinOf b = z := by
        funext i
        rcases hz i with h|h <;> norm_num [spinOf,b,h]
      have hsub : (Finset.univ.filter fun i => a i ≠ b i) ⊆ T := by
        intro i hi
        by_contra hn
        have he := (congrFun hspin i).trans ((hfix i hn).trans (hpin i hn))
        have hh := (Finset.mem_filter.mp hi).2
        cases h1 : a i <;> cases h2 : b i <;> norm_num [spinOf,h1,h2] at he <;> simp [h1,h2] at hh
      rw [wEnergy_one, ← hspin]
      apply le_of_not_gt
      intro h
      exact hno ⟨b, (vertex_subunit_iff_satBy F b).mp h,(Finset.card_le_card hsub).trans hr⟩
  · rintro ⟨b,hs,hd⟩
    refine ⟨Finset.univ.filter (fun i => a i ≠ b i), spinOf b, hd, ?_, ?_,
      (vertex_subunit_iff_satBy F b).mpr hs⟩
    · intro i
      unfold spinOf
      split <;> constructor <;> norm_num
    · intro i hi
      have he : a i = b i := by simpa using hi
      simp [spinOf,he]

theorem capPrepared_box_escape_iff (G : ℕ) (s : Finset (Fin (G+1))) (r : ℕ) :
    (∃ (T : Finset _) (x : Fin (3+2*(G+1)) → ℝ), T.card ≤ r ∧ (∀ i, InBox (x i)) ∧
      (∀ i ∉ T, x i = spinOf (capPrepared G s) i) ∧ (capTrap G).toSystem.totalEnergy x < 1) ↔
      G+2 ≤ s.card+r :=
  (sparse_box_subunit_iff _ (capTrap_distinct G) _ r).trans (capPrepared_solution_radius_iff G s r)

theorem layerTrap_box_escape_iff (d r : ℕ) :
    (∃ (T : Finset _) (x : Fin (3*(d+1)) → ℝ), T.card ≤ r ∧ (∀ i, InBox (x i)) ∧
      (∀ i ∉ T, x i = spinOf (fun _ => false) i) ∧ (layerTrap d).toSystem.totalEnergy x < 1) ↔ d+1 ≤ r := by
  rw [sparse_box_subunit_iff _ (layerTrap_distinct d)]
  constructor
  · rintro ⟨b,hs,hr⟩
    exact (layerTrap_solution_weight d b hs).trans ((hammingLe_allFalse_iff _).mp hr)
  · intro h
    exact ⟨layerWitness d, layerTrap_witness d, (hammingLe_allFalse_iff _).mpr (by rwa [layerWitness_card])⟩

/-- An additive approximation with error strictly below one half to an attained
box minimum decides SAT by one threshold comparison. -/
theorem box_min_half_approx_decides {n m : ℕ} (F : Formula3 n m) (hD : F.Distinct)
    (v estimate : ℝ) (hmin : ∀ x, (∀ i, InBox (x i)) → v ≤ F.toSystem.totalEnergy x)
    (hatt : ∃ x, (∀ i, InBox (x i)) ∧ F.toSystem.totalEnergy x = v)
    (herr : |estimate-v| < 1/2) : F.satisfiable ↔ estimate < 1/2 := by
  obtain ⟨he₁,he₂⟩ := abs_lt.mp herr
  constructor
  · rintro ⟨a,ha⟩
    have hempty : violSet F a = ∅ := by ext j; simp [violSet,ha j]
    have h := hmin (spinOf a) (by intro i; simp only [spinOf]; split <;> constructor <;> norm_num)
    rw [totalEnergy_spinOf_eq_violCard, hempty] at h
    simp only [Finset.card_empty,Nat.cast_zero] at h
    linarith
  · intro h
    obtain ⟨x,hx,hval⟩ := hatt
    exact (headline_gap_one F hD).2 ⟨x,hx,by linarith⟩

/-- Every fixed flip budget fails already on satisfiable, degree-three exact 3-CNF. -/
theorem bounded_flip_keystone_false (k : ℕ) :
    ∃ (n m : ℕ) (F : Formula3 n m) (a : Fin n → Bool),
      F.Distinct ∧ (∀ i, (F.occurrences i).card ≤ 3) ∧ F.satisfiable ∧
      F.toSystem.totalEnergy (spinOf a) = 1 ∧
      ∀ b, hammingLe a b k → F.toSystem.totalEnergy (spinOf a) ≤ F.toSystem.totalEnergy (spinOf b) := by
  let F := layerTrap k
  let a : Fin (3*(k+1)) → Bool := fun _ => false
  have he : F.toSystem.totalEnergy (spinOf a) = 1 := by
    rw [totalEnergy_spinOf_eq_violCard, layerTrap_origin_viol]
    simp
  refine ⟨_,_,F,a,layerTrap_distinct k,layerTrap_degree k,⟨_,layerTrap_witness k⟩,he,?_⟩
  intro b hb
  rw [he]
  by_contra! h
  have lower := layerTrap_solution_weight k b ((vertex_subunit_iff_satBy F b).1 h)
  have upper := (hammingLe_allFalse_iff _).mp hb
  omega

/-- Index the cap formula by its core clause and its guarded core literals. -/
def capClauseEquiv (G : ℕ) : Option (Fin 3 × Fin (G+1)) ≃ Fin (1+3*(G+1)) where
  toFun
    | none => 0
    | some (j,i) => capGuard G j i
  invFun q := if h : q.val = 0 then none else
    some (⟨(q.val-1)%3,by omega⟩,⟨(q.val-1)/3,by have := q.isLt; omega⟩)
  left_inv q := by
    rcases q with _ | ⟨j,i⟩
    · simp
    · have hn : (capGuard G j i).val ≠ 0 := by dsimp [capGuard]; omega
      dsimp only
      rw [dite_eq_right hn, Option.some.injEq, Prod.mk.injEq]
      exact ⟨Fin.ext (by dsimp [capGuard]; have := j.isLt; omega),
        Fin.ext (by dsimp [capGuard]; have := j.isLt; omega)⟩
  right_inv q := by
    dsimp only
    by_cases h : q.val = 0
    · rw [dite_eq_left h]
      exact Fin.ext h.symm
    · rw [dite_eq_right h]
      apply Fin.ext
      dsimp [capGuard]
      omega

/-- Exact factorization in true-bit probability coordinates. -/
theorem capTrap_energy_probability (G : ℕ) (p : Fin (3+2*(G+1)) → ℝ) :
    (capTrap G).toSystem.totalEnergy (fun v => 2*p v-1) =
      (∏ j, (1-p (capX G j))) +
      (∑ j, p (capX G j)) * ∑ i, (1-p (capA G i))*(1-p (capB G i)) := by
  classical
  let E := fun q => (capTrap G).toSystem.clauseEnergy (fun v => 2*p v-1) q
  change (∑ q, E q) = _
  rw [← (capClauseEquiv G).sum_comp E, Fintype.sum_option]
  have root : E 0 = ∏ j, (1-p (capX G j)) := by
    simp [E, ClauseSystem.clauseEnergy, Formula3.toSystem, capTrap_zero, literalDefect, Fin.prod_univ_three] <;> ring
  have guard (j : Fin 3) (i : Fin (G+1)) :
      E (capGuard G j i) = p (capX G j) * ((1-p (capA G i))*(1-p (capB G i))) := by
    simp [E, ClauseSystem.clauseEnergy, Formula3.toSystem, capTrap_guard, literalDefect, Fin.prod_univ_three] <;> ring
  simp only [capClauseEquiv, Equiv.coe_fn_mk, root, Fintype.sum_prod_type, guard, ← Finset.mul_sum,
    ← Finset.sum_mul]

/-- All coordinates can vary at once. While each guard's true probability is at most r
and the combined guard penalty is at least one, energy cannot fall below one. -/
theorem capTrap_dense_box_barrier (G : ℕ) (p : Fin (3+2*(G+1)) → ℝ) (r : ℝ)
    (hr : r ≤ 1) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ r)
    (hbar : 1 ≤ ((G:ℝ)+1)*(1-r)^2) :
    1 ≤ (capTrap G).toSystem.totalEnergy (fun v => 2*p v-1) := by
  rw [capTrap_energy_probability]
  have guards : 1 ≤ ∑ i, (1-p (capA G i))*(1-p (capB G i)) := by
    calc
      1 ≤ ((G:ℝ)+1)*(1-r)^2 := hbar
      _ = ∑ _ : Fin (G+1), (1-r)*(1-r) := by simp [pow_two]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul (by linarith [(hp (capA G i)).2])
        (by linarith [(hp (capB G i)).2]) (by linarith) (by linarith [(hp (capA G i)).2])
  have pc (j : Fin 3) := hp (capX G j)
  have hu : 1 ≤ (∏ j, (1-p (capX G j))) + ∑ j, p (capX G j) := by
    rw [Fin.prod_univ_three, Fin.sum_univ_three]
    nlinarith [mul_nonneg (pc 0).1 (pc 1).1, mul_nonneg (pc 0).1 (pc 2).1,
      mul_nonneg (mul_nonneg (pc 1).1 (pc 2).1) (show 0 ≤ 1-p (capX G 0) by linarith [(pc 0).2])]
  exact hu.trans (add_le_add_right (le_mul_of_one_le_right (Finset.sum_nonneg fun j _ => (pc j).1) guards) _)

/-- The guard bound is sharp. Put probability r on every guard, r on the first
core literal, and zero on the other two. -/
theorem capTrap_dense_box_escape_iff (G : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (∃ p : Fin (3+2*(G+1)) → ℝ, (∀ v, 0 ≤ p v ∧ p v ≤ r) ∧
      (capTrap G).toSystem.totalEnergy (fun v => 2*p v-1) < 1) ↔
    ((G:ℝ)+1)*(1-r)^2 < 1 := by
  constructor
  · rintro ⟨p,hp,h⟩
    by_contra! hn
    exact (not_le.mpr h) (capTrap_dense_box_barrier G p r hr1 hp hn)
  · intro h
    have hr : 0 < r := by
      by_contra! hn
      have he : r = 0 := by linarith
      rw [he] at h
      norm_num at h
      exact (Nat.cast_nonneg G).not_gt h
    let p (v : Fin (3+2*(G+1))) : ℝ := if v.val = 1 ∨ v.val = 2 then 0 else r
    refine ⟨p, fun v => by dsimp [p]; split <;> simp [hr0], ?_⟩
    have ha (i : Fin (G+1)) : p (capA G i) = r := by
      simp [p,capA] <;> omega
    have hb (i : Fin (G+1)) : p (capB G i) = r := by
      simp [p,capB] <;> omega
    rw [capTrap_energy_probability]
    simp only [ha,hb,Finset.sum_const,Finset.card_univ,Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
    simp [Fin.prod_univ_three, Fin.sum_univ_three, p,capX] <;>
      nlinarith [mul_pos hr (sub_pos.mpr h)]

/-- Seven of the eight sign clauses give a pure cubic defect at the all-false corner. -/
theorem sevenClause_energy_exact (x : Fin 3 → ℝ) :
    bsetCube7.toSystem.totalEnergy x = 1 - (1+x 0)*(1+x 1)*(1+x 2)/8 := by
  norm_num [ClauseSystem.totalEnergy, ClauseSystem.clauseEnergy, Formula3.toSystem,
    bsetCube7, astraCube8, literalDefect, Fin.sum_univ_succ, Fin.prod_univ_three] <;> ring

theorem sevenClause_flat_pair_faces (x : Fin 3 → ℝ) (hx : ∃ k, x k = -1) :
    bsetCube7.toSystem.totalEnergy x = 1 := by
  obtain ⟨k,hk⟩ := hx
  rw [sevenClause_energy_exact]
  fin_cases k <;> simp_all

theorem sevenClause_diagonal_gain (t : ℝ) :
    bsetCube7.toSystem.totalEnergy (fun _ => -1+t) = 1-t^3/8 := by
  rw [sevenClause_energy_exact]
  ring

/-- Q7. Eight coefficients suffice on an entire three-coordinate slice. -/
theorem totalEnergy_update3_trilinear {n m : ℕ} (S : ClauseSystem n m) (hD : S.Distinct)
    (x : Fin n → ℝ) {i j k : Fin n} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    ∃ p a b c ab ac bc abc : ℝ, ∀ u v w : ℝ,
      S.totalEnergy (Function.update (Function.update (Function.update x k w) i u) j v) =
        p + a*u + b*v + c*w + ab*u*v + ac*u*w + bc*v*w + abc*u*v*w := by
  obtain ⟨p,a,b,ab,h0⟩ := s116_totalEnergy_update2_bilinear S hD (Function.update x k 0) hij
  obtain ⟨q,A,B,AB,h1⟩ := s116_totalEnergy_update2_bilinear S hD (Function.update x k 1) hij
  refine ⟨p,a,b,q-p,ab,A-a,B-b,AB-ab,?_⟩
  intro u v w
  let V (t : ℝ) := S.totalEnergy (Function.update (Function.update (Function.update x k t) i u) j v)
  have hf : V w = V 0 + w*(V 1 - V 0) := by
    obtain ⟨l,s,hs⟩ := totalEnergy_update_affine S hD (Function.update (Function.update x i u) j v) k
    simp only [V, Function.update_comm hki, Function.update_comm hkj, hs]
    ring
  change V w = _
  rw [hf]
  dsimp only [V]
  rw [h0,h1]
  ring

/-- Four distinct triples. Each of the six variables occurs twice. -/
def parityCycleVars : Fin 4 → Fin 3 → Fin 6 :=
  ![![0,1,2], ![0,3,4], ![1,3,5], ![2,4,5]]

def parityOfTriple (u : Fin 3 → Bool) : Bool := (u 0 ^^ u 1) ^^ u 2

/-- No global Boolean assignment realizes these four parity marginals. -/
theorem parityCycle_inconsistent :
    ∀ a : Fin 6 → Bool, ¬ ∀ j : Fin 4,
      parityOfTriple (fun k => a (parityCycleVars j k)) = decide (j = 3) := by decide

/-- Clearing denominator four, each target parity has four allowed local
atoms. Every assignment to any two distinct positions has mass one. -/
theorem tripleParity_uniform_pair_marginals :
    ∀ target : Bool,
      (Finset.univ.filter (fun u : Fin 3 → Bool => parityOfTriple u = target)).card = 4 ∧
      ∀ (i j : Fin 3), i ≠ j → ∀ a b : Bool,
        (Finset.univ.filter (fun u : Fin 3 → Bool =>
          parityOfTriple u = target ∧ u i = a ∧ u j = b)).card = 1 := by decide

theorem parityCycle_local_global_gap :
    (∀ i j : Fin 4, i ≠ j →
        ((Finset.univ.image (parityCycleVars i)) ∩ (Finset.univ.image (parityCycleVars j))).card ≤ 2) ∧
    (∀ j : Fin 4, ∀ i k : Fin 3, i ≠ k → ∀ b c : Bool,
      (Finset.univ.filter (fun u : Fin 3 → Bool =>
        parityOfTriple u = decide (j = 3) ∧ u i = b ∧ u k = c)).card = 1) ∧
    ¬ ∃ a : Fin 6 → Bool, ∀ j : Fin 4,
      parityOfTriple (fun k => a (parityCycleVars j k)) = decide (j = 3) := by
  refine ⟨by decide, fun j => (tripleParity_uniform_pair_marginals _).2, ?_⟩
  rintro ⟨a,ha⟩
  exact parityCycle_inconsistent a ha

/-- B-093: the extreme points of the fractional assignment polytope. -/
theorem assignment_extreme_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    X ∈ Set.extremePoints ℝ (doublyStochastic ℝ (Fin n)) ↔
      ∃ σ : Equiv.Perm (Fin n), σ.permMatrix ℝ = X := by
  rw [extremePoints_doublyStochastic]
  rfl

/-- Any fractional assignment admits a permutation of no greater cost,
for every real linear cost. This includes dimension zero. -/
theorem assignment_integral_cost {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (hX : X ∈ doublyStochastic ℝ (Fin n))
    (cost : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ) :
    ∃ σ : Equiv.Perm (Fin n), cost (σ.permMatrix ℝ) ≤ cost X := by
  rw [← SetLike.mem_coe, doublyStochastic_eq_convexHull_permMatrix] at hX
  obtain ⟨_, ⟨σ, rfl⟩, h⟩ := (cost.concaveOn (convex_univ)).exists_le_of_mem_convexHull (by simp) hX
  exact ⟨σ,h⟩

/-- A degree-one variable linked cyclically to itself has a tautological Boolean
implication but a non-affine displayed link energy. The other literals of its
original positive 3-clause may be pinned true, making its clause energy zero. -/
theorem single_copy_link_not_affine :
    ¬ ∃ p q : ℝ, ∀ x : ℝ, InBox x → ((1+x)/2)*((1-x)/2) = p+q*x := by
  rintro ⟨p,q,h⟩
  have ha := h (-1) (by constructor <;> norm_num)
  have hb := h 1 (by constructor <;> norm_num)
  have hc := h 0 (by constructor <;> norm_num)
  linarith

/-- In a positive three-literal clause with two spins pinned at -1, the remaining
clause defect is (1-x)/2. The cosine lift has a stationary angle at the wrong wall. -/
theorem cosine_lift_stationary_at_nonminimum :
    HasDerivAt (fun θ : ℝ => (1 - Real.cos θ)/2) 0 Real.pi ∧
    (∀ x : ℝ, -1 < x → x ≤ 1 → (1-x)/2 < (1-(-1:ℝ))/2) := by
  constructor
  · simpa using (((hasDerivAt_const Real.pi (1:ℝ)).sub (Real.hasDerivAt_cos Real.pi)).div_const 2)
  · intro x hx _
    linarith

/-- Instrument the multiplication that extends a product of literal factors. -/
def countedFactorMul (v : ℝ × ℕ) (a : ℝ) : ℝ × ℕ := (v.1*a,v.2+1)

/-- Inputs are the three already formed literal defects for each clause. -/
def countedEnergy : List (Fin 3 → ℝ) → ℝ × ℕ
  | [] => (0,0)
  | f :: fs =>
    let p := countedFactorMul (countedFactorMul (countedFactorMul (1,0) (f 0)) (f 1)) (f 2)
    let tail := countedEnergy fs
    (p.1+tail.1, p.2+tail.2)

theorem countedEnergy_spec (fs : List (Fin 3 → ℝ)) :
    countedEnergy fs = ((fs.map (fun f => ∏ j, f j)).sum,3*fs.length) := by
  induction fs with
  | nil => simp [countedEnergy]
  | cons f fs ih =>
    simp [countedEnergy, countedFactorMul, ih, Fin.prod_univ_three, Nat.mul_add, add_comm,
      mul_assoc]

theorem countedEnergy_formula {n m : ℕ} (S : ClauseSystem n m) (x : Fin n → ℝ) :
    countedEnergy (List.ofFn (fun j k => literalDefect (S.q j k) (x (S.v j k)))) =
      (S.totalEnergy x,3*m) := by
  rw [countedEnergy_spec]
  simp [ClauseSystem.totalEnergy, ClauseSystem.clauseEnergy, List.map_ofFn, List.sum_ofFn, Function.comp_def]

/-- Euler ordinate at time k*h for t'=1, y'=y-t²+2t, starting at (0,0). -/
def quadraticEuler (h : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => let y := quadraticEuler h k; y + h*(y-(k*h)^2+2*(k*h))

theorem quadraticTrajectory_solves (t : ℝ) :
    HasDerivAt (fun u : ℝ => u^2) (t^2-t^2+2*t) t := by
  simpa using hasDerivAt_pow 2 t

theorem quadraticEuler_exact_error (h : ℝ) (k : ℕ) :
    (k*h)^2-quadraticEuler h k = h*((1+h)^k-1) := by
  induction k with
  | zero => simp [quadraticEuler]
  | succ k ih =>
    rw [quadraticEuler, Nat.cast_succ, pow_succ]
    have hy : quadraticEuler h k = (k*h)^2 - h*((1+h)^k-1) := by linarith
    rw [hy]
    ring

/-- K equal Euler steps per unit of time. The error at time T is at least
(2^T-1)/K even though the exact trajectory and its derivative are polynomials. -/
theorem quadraticEuler_block_lower (K T : ℕ) (hK : 0 < K) :
    ((2:ℝ)^T-1)/K ≤ ((K*T:ℕ)*(1/(K:ℝ)))^2 - quadraticEuler (1/K) (K*T) := by
  rw [quadraticEuler_exact_error, pow_mul]
  have hp : (0:ℝ) < K := by exact_mod_cast hK
  have h := one_add_mul_le_pow (a := 1/(K:ℝ)) (by linarith [one_div_pos.mpr hp] : -2 ≤ 1/(K:ℝ)) K
  have htwo : (2:ℝ) ≤ (1+1/(K:ℝ))^K := by
    calc
      (2:ℝ) = 1 + K*(1/(K:ℝ)) := by field_simp <;> ring
      _ ≤ _ := h
  have hpows := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) htwo T
  rw [div_eq_mul_inv, one_div, mul_comm (K:ℝ)⁻¹]
  simpa only [one_div] using mul_le_mul_of_nonneg_right (sub_le_sub_right hpows 1) (inv_nonneg.mpr hp.le)

open Matrix in
/-- Orthogonality of a vector to its image under a real skew-symmetric matrix. -/
theorem skew_real_quadratic_zero {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (hA : A.transpose = -A) (x : ι → ℝ) : x ⬝ᵥ A *ᵥ x = 0 := by
  have he := dotProduct_transpose_mulVec A x x
  rw [hA, neg_mulVec, dotProduct_neg] at he
  linarith

open Matrix in
/-- A real skew-symmetric determinant is nonnegative in every finite dimension. -/
theorem skew_real_det_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.transpose = -A) : 0 ≤ A.det := by
  let B (t : ℝ) := (1-t) • (1 : Matrix ι ι ℝ) + t • A
  let f := fun t => (B t).det
  have h0 : f 0 = 1 := by simp [f,B]
  have h1 : f 1 = A.det := by simp [f,B]
  have hc : Continuous f := by dsimp [f,B]; fun_prop
  by_contra! hn
  have hz : 0 ∈ Set.Icc (f 1) (f 0) := ⟨by linarith,by linarith⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1) hc.continuousOn hz
  have hne : t ≠ 1 := by rintro rfl; linarith
  obtain ⟨x,hx,hker⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := B t)).2 he
  have hdot := congrArg (fun v => x ⬝ᵥ v) hker
  simp only [B, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    skew_real_quadratic_zero A hA x, smul_eq_mul, mul_zero, add_zero, dotProduct_zero] at hdot
  exact hx (dotProduct_self_eq_zero.mp ((mul_eq_zero.mp hdot).resolve_left (by intro h; apply hne; linarith)))

open Matrix in
theorem skew_real_det_odd {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : A.transpose = -A) (ho : Odd (Fintype.card ι)) : A.det = 0 := by
  have h := congrArg Matrix.det hA
  rw [det_transpose, det_neg, ho.neg_one_pow] at h
  linarith

/-- Distinct primes have no common positive log-frequency return on any circle
of positive circumference. Times and the circumference are real. -/
theorem distinct_prime_logs_no_common_return {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    ¬ ((↑(t*Real.log p) : AddCircle L) = 0 ∧ (↑(t*Real.log q) : AddCircle L) = 0) := by
  rintro ⟨h1,h2⟩
  obtain ⟨a,ha⟩ := (AddCircle.coe_eq_zero_iff L).mp h1
  obtain ⟨b,hb⟩ := (AddCircle.coe_eq_zero_iff L).mp h2
  simp only [zsmul_eq_mul] at ha hb
  have hpl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hql : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have ha' : (0:ℝ) < a := pos_of_mul_pos_left (ha.symm ▸ mul_pos ht hpl) hL.le
  have hb' : (0:ℝ) < b := pos_of_mul_pos_left (hb.symm ▸ mul_pos ht hql) hL.le
  have hai : 0 < a := by exact_mod_cast ha'
  have hbi : 0 < b := by exact_mod_cast hb'
  have hlog : (b:ℝ)*Real.log p = (a:ℝ)*Real.log q := by
    apply (mul_left_cancel₀ ht.ne')
    calc
      t*((b:ℝ)*Real.log p) = b*(t*Real.log p) := by ring
      _ = a*(t*Real.log q) := by rw [← ha, ← hb]; ring
      _ = _ := by ring
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hca : (a.toNat:ℝ) = a := by exact_mod_cast Int.toNat_of_nonneg hai.le
  have hcb : (b.toNat:ℝ) = b := by exact_mod_cast Int.toNat_of_nonneg hbi.le
  have he : (p:ℝ)^b.toNat = (q:ℝ)^a.toNat := by
    apply (Real.strictMonoOn_log.injOn (by exact pow_pos hp0 _) (by exact pow_pos hq0 _))
    simpa only [Real.log_pow, hca, hcb] using hlog
  have heN : p^b.toNat = q^a.toNat := by exact_mod_cast he
  have hd : p ∣ q^a.toNat := heN ▸ dvd_pow_self p (by omega)
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd))

/-- The four-dimensional Pfaffian formula for the entries of any real skew matrix. -/
theorem skew_four_det_pfaffian_square (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.transpose = -A) :
    A.det = (A 0 1*A 2 3 - A 0 2*A 1 3 + A 0 3*A 1 2)^2 := by
  have hs (i j : Fin 4) : A j i = -A i j := congrFun (congrFun hA i) j
  have hd (i : Fin 4) : A i i = 0 := by linarith [hs i i]
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove,
    hd, hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3] <;> ring

end
