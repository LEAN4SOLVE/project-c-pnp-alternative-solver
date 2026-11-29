import Base

noncomputable section

/-! ### §117.1  The degree-three moment body: 3-SAT as linear feasibility over a CONVEX set

    `cTubeFeasible_iff_sat` (§125) makes satisfiability equivalent to feasibility of a
    *quadratically constrained* system, and `cSegre_midpoint` shows the constraint set there is
    NOT convex, so no linear-programming argument applies to it.  This subsection replaces that
    set by the convex hull of the lifted Boolean vertices -- the degree-three moment body -- and
    shows the equivalence survives verbatim while the set becomes convex and the objective stays
    the SAME linear functional `cLiftEnergy`.  That is the first convex statement of the
    keystone in this project. -/

/-- [Fable] a convex weight on the Boolean cube. -/
def s117_IsWeight {n : ℕ} (w : (Fin n → Bool) → ℝ) : Prop :=
  (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1

/-- [Fable] the degree-`≤ 3` moment body: the convex hull of the lifted Boolean vertices
    `cLiftAt (spinOf a)`.  Membership is the only non-linear ingredient anywhere in the
    reformulation below. -/
def s117_InMomentBody {n : ℕ} (Y : cLiftIndex n → ℝ) : Prop :=
  ∃ w : (Fin n → Bool) → ℝ, s117_IsWeight w ∧ Y = ∑ a, w a • cLiftAt (spinOf a)

theorem s117_violSet_eq_empty_iff {n m : ℕ} (F : Formula3 n m) (a : Fin n → Bool) :
    violSet F a = ∅ ↔ F.satBy a := by
  classical
  constructor
  · intro h j
    by_contra hj
    have hmem : j ∈ violSet F a := by simp [violSet, hj]
    rw [h] at hmem
    simp at hmem
  · intro h
    ext j
    simp [violSet, h j]

theorem s117_violCard_eq_zero_iff {n m : ℕ} (F : Formula3 n m) (a : Fin n → Bool) :
    (violSet F a).card = 0 ↔ F.satBy a := by
  rw [Finset.card_eq_zero]
  exact s117_violSet_eq_empty_iff F a

/-- [Fable] the energy of a moment point is the `w`-average of the violated-clause counts.
    Exact, every `n`, every `m`. -/
theorem s117_momentBody_energy {n m : ℕ} (F : Formula3 n m) (hF : F.Distinct)
    (w : (Fin n → Bool) → ℝ) :
    cLiftEnergy F.toSystem (∑ a, w a • cLiftAt (spinOf a))
      = ∑ a, w a * ((violSet F a).card : ℝ) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul, cLiftEnergy_exact _ (F.toSystem_distinct hF),
    totalEnergy_spinOf_eq_violCard]

/-- [Fable] the objective is nonnegative on the whole body. -/
theorem s117_momentBody_energy_nonneg {n m : ℕ} (F : Formula3 n m) (hF : F.Distinct)
    {w : (Fin n → Bool) → ℝ} (hw : ∀ a, 0 ≤ w a) :
    0 ≤ cLiftEnergy F.toSystem (∑ a, w a • cLiftAt (spinOf a)) := by
  rw [s117_momentBody_energy F hF w]
  exact Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (Nat.cast_nonneg _)

/-- [Fable] **the convex keystone.**  3-SAT is exactly the question whether the fixed linear
    functional `cLiftEnergy` attains the value `0` on the convex moment body.  Both directions,
    every `n`, every `m`, no tolerance and no penalty parameter. -/
theorem s117_sat_iff_momentBody_zero {n m : ℕ} (F : Formula3 n m) (hF : F.Distinct) :
    F.satisfiable ↔ ∃ Y, s117_InMomentBody Y ∧ cLiftEnergy F.toSystem Y = 0 := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    have hsum : ∑ b : Fin n → Bool, (if b = a then (1:ℝ) else 0) • cLiftAt (spinOf b)
        = cLiftAt (spinOf a) := by
      rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a) (fun b _ hb => by simp [hb])]
      simp
    refine ⟨cLiftAt (spinOf a), ⟨fun b => if b = a then 1 else 0, ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro b; by_cases hb : b = a <;> simp [hb]
    · simp
    · exact hsum.symm
    · rw [cLiftEnergy_exact _ (F.toSystem_distinct hF), totalEnergy_spinOf_eq_violCard]
      have : violSet F a = ∅ := (s117_violSet_eq_empty_iff F a).2 ha
      rw [this]; simp
  · rintro ⟨Y, ⟨w, ⟨hw0, hw1⟩, hY⟩, hzero⟩
    rw [hY, s117_momentBody_energy F hF w] at hzero
    have hterm : ∀ a : Fin n → Bool, a ∈ (Finset.univ : Finset (Fin n → Bool)) →
        w a * ((violSet F a).card : ℝ) = 0 := by
      refine (Finset.sum_eq_zero_iff_of_nonneg ?_).1 hzero
      intro a _
      exact mul_nonneg (hw0 a) (Nat.cast_nonneg _)
    obtain ⟨a, ha⟩ : ∃ a : Fin n → Bool, w a ≠ 0 := by
      by_contra hall
      have hz : ∀ a : Fin n → Bool, w a = 0 := by
        intro a
        by_contra hne
        exact hall ⟨a, hne⟩
      rw [Finset.sum_congr rfl fun a _ => hz a] at hw1
      simp at hw1
    have hcard : ((violSet F a).card : ℝ) = 0 := by
      have := hterm a (Finset.mem_univ a)
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h ha
      · exact h
    exact ⟨a, (s117_violCard_eq_zero_iff F a).1 (by exact_mod_cast hcard)⟩

/-- [Fable] the moment body is CONVEX.  This is the exact point of contrast with
    `cSegre_midpoint`: the small-residual "tube" of Part C is not convex, so the Khachiyan /
    Karmarkar appeal in B-146 does not reach it, while the body below is closed under convex
    combination by construction. -/
theorem s117_momentBody_convex {n : ℕ} {Y Z : cLiftIndex n → ℝ}
    (hY : s117_InMomentBody Y) (hZ : s117_InMomentBody Z) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : s117_InMomentBody (t • Y + (1 - t) • Z) := by
  obtain ⟨u, ⟨hu0, hu1⟩, hYu⟩ := hY
  obtain ⟨v, ⟨hv0, hv1⟩, hZv⟩ := hZ
  refine ⟨fun a => t * u a + (1 - t) * v a, ⟨?_, ?_⟩, ?_⟩
  · intro a
    exact add_nonneg (mul_nonneg ht0 (hu0 a)) (mul_nonneg (by linarith) (hv0 a))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu1, hv1]; ring
  · rw [hYu, hZv, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul, smul_smul, ← add_smul]

/-- [Fable] every point of the body has objective at least the minimum violated count.  With the
    vertex that attains it, this says the linear minimum over the convex body EQUALS the minimum
    number of violated clauses -- the relaxation is exact, with no integrality gap. -/
theorem s117_momentBody_energy_ge_min {n m : ℕ} (F : Formula3 n m) (hF : F.Distinct)
    {w : (Fin n → Bool) → ℝ} (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    (a0 : Fin n → Bool) (hmin : ∀ a, (violSet F a0).card ≤ (violSet F a).card) :
    ((violSet F a0).card : ℝ) ≤ cLiftEnergy F.toSystem (∑ a, w a • cLiftAt (spinOf a)) := by
  rw [s117_momentBody_energy F hF w]
  have hle : ∑ a : Fin n → Bool, w a * ((violSet F a0).card : ℝ)
      ≤ ∑ a : Fin n → Bool, w a * ((violSet F a).card : ℝ) := by
    refine Finset.sum_le_sum fun a _ => ?_
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmin a) (hw0 a)
  calc ((violSet F a0).card : ℝ)
      = ∑ a : Fin n → Bool, w a * ((violSet F a0).card : ℝ) := by
        rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ _ := hle

/-- [Fable] and the minimum IS attained inside the body, at a lifted vertex. -/
theorem s117_momentBody_min_attained {n m : ℕ} (F : Formula3 n m) (hF : F.Distinct)
    (a0 : Fin n → Bool) :
    s117_InMomentBody (cLiftAt (spinOf a0)) ∧
      cLiftEnergy F.toSystem (cLiftAt (spinOf a0)) = ((violSet F a0).card : ℝ) := by
  classical
  refine ⟨⟨fun b => if b = a0 then 1 else 0, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro b; by_cases hb : b = a0 <;> simp [hb]
  · simp
  · rw [Finset.sum_eq_single_of_mem a0 (Finset.mem_univ a0) (fun b _ hb => by simp [hb])]
    simp
  · rw [cLiftEnergy_exact _ (F.toSystem_distinct hF), totalEnergy_spinOf_eq_violCard]

/-! ### §117.2  The exact law of a vertex move, and the only obstruction to one-flip descent -/

/-- [Fable] flip every variable of `S`, leave the rest. -/
def s117_flipOn {n : ℕ} (S : Finset (Fin n)) (a : Fin n → Bool) : Fin n → Bool :=
  fun i => if i ∈ S then !(a i) else a i

theorem s117_flipOn_mem {n : ℕ} {S : Finset (Fin n)} {a : Fin n → Bool} {i : Fin n}
    (h : i ∈ S) : s117_flipOn S a i = !(a i) := by
  simp [s117_flipOn, h]

theorem s117_flipOn_not_mem {n : ℕ} {S : Finset (Fin n)} {a : Fin n → Bool} {i : Fin n}
    (h : i ∉ S) : s117_flipOn S a i = a i := by
  simp [s117_flipOn, h]

/-- [Fable] the slots of clause `j` whose literal is TRUE at `a`. -/
def s117_trueSlots {n m : ℕ} (F : Formula3 n m) (j : Fin m) (a : Fin n → Bool) : Finset (Fin 3) :=
  Finset.univ.filter fun k => a ((F j).1 k) = !((F j).2 k)

theorem s117_holds_iff_trueSlots_nonempty {n m : ℕ} (F : Formula3 n m) (j : Fin m)
    (a : Fin n → Bool) : (F j).holds a ↔ (s117_trueSlots F j a).Nonempty := by
  classical
  simp [Clause3.holds, s117_trueSlots, Finset.filter_nonempty_iff]

/-- [Fable] **the exact law of a vertex move.**  Clause `j` is violated after flipping the set `S`
    precisely when `S` contains the variable of each TRUE slot and of no FALSE slot.  Every `n`,
    every `m`, every `S` -- no bound on `S.card`.  Both trap mechanisms in the project are
    corollaries: a violated clause is repaired by any `S` that touches it, and a satisfied clause
    can only be broken by flipping ALL of its true literals and none of its false ones. -/
theorem s117_viol_after_flip_iff {n m : ℕ} (F : Formula3 n m) (S : Finset (Fin n))
    (a : Fin n → Bool) (j : Fin m) :
    ¬ (F j).holds (s117_flipOn S a) ↔
      ∀ k, (a ((F j).1 k) = !((F j).2 k) ↔ (F j).1 k ∈ S) := by
  classical
  simp only [Clause3.holds, not_exists]
  constructor
  · intro h k
    have hk := h k
    by_cases hm : (F j).1 k ∈ S
    · rw [s117_flipOn_mem hm] at hk
      refine ⟨fun _ => hm, fun _ => ?_⟩
      revert hk
      cases a ((F j).1 k) <;> cases (F j).2 k <;> simp
    · rw [s117_flipOn_not_mem hm] at hk
      exact ⟨fun ht => absurd ht hk, fun hc => absurd hc hm⟩
  · intro h k
    have hk := h k
    by_cases hm : (F j).1 k ∈ S
    · rw [s117_flipOn_mem hm, hk.2 hm]
      simp
    · rw [s117_flipOn_not_mem hm]
      intro hc
      exact hm (hk.1 hc)

/-- [Fable] a violated clause is repaired by ANY flip set that touches one of its variables. -/
theorem s117_violated_repaired_of_touch {n m : ℕ} (F : Formula3 n m) (S : Finset (Fin n))
    (a : Fin n → Bool) (j : Fin m) (hviol : ¬ (F j).holds a)
    {k : Fin 3} (hk : (F j).1 k ∈ S) : (F j).holds (s117_flipOn S a) := by
  by_contra hcon
  rw [s117_viol_after_flip_iff] at hcon
  exact hviol ⟨k, (hcon k).2 hk⟩

/-- [Fable] a clause satisfied by two slots on DIFFERENT variables survives every single flip. -/
theorem s117_two_true_slots_survive_single_flip {n m : ℕ} (F : Formula3 n m)
    (a : Fin n → Bool) (j : Fin m) (i : Fin n) {k₁ k₂ : Fin 3}
    (h₁ : a ((F j).1 k₁) = !((F j).2 k₁)) (h₂ : a ((F j).1 k₂) = !((F j).2 k₂))
    (hne : (F j).1 k₁ ≠ (F j).1 k₂) : (F j).holds (s117_flipOn {i} a) := by
  classical
  by_contra hcon
  rw [s117_viol_after_flip_iff] at hcon
  have m₁ : (F j).1 k₁ ∈ ({i} : Finset (Fin n)) := (hcon k₁).1 h₁
  have m₂ : (F j).1 k₂ ∈ ({i} : Finset (Fin n)) := (hcon k₂).1 h₂
  rw [Finset.mem_singleton] at m₁ m₂
  exact hne (m₁.trans m₂.symm)

/-- [Fable] a clause satisfied by exactly one slot has both other literals false.  This is the
    "critically satisfied" guard, and §117.2 shows it is the ONLY thing that can stop a one-flip
    descent. -/
theorem s117_critical_other_slots_false {n m : ℕ} (F : Formula3 n m) (a : Fin n → Bool)
    (j : Fin m) {k₀ : Fin 3} (hone : s117_trueSlots F j a = {k₀}) {k : Fin 3} (hk : k ≠ k₀) :
    a ((F j).1 k) = (F j).2 k := by
  classical
  have hne : a ((F j).1 k) ≠ !((F j).2 k) := by
    intro hcon
    have hmem : k ∈ s117_trueSlots F j a := by
      simp only [s117_trueSlots, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hcon
    rw [hone, Finset.mem_singleton] at hmem
    exact hk hmem
  revert hne
  cases a ((F j).1 k) <;> cases (F j).2 k <;> simp

/-- [Fable] **no critical clause implies strict one-flip descent.**  If at the vertex `a` every
    satisfied clause is satisfied twice over, then flipping any variable of any violated clause
    strictly lowers the violated count.  Every `n`, every `m`.  Together with
    `s117_critical_other_slots_false` this isolates the entire obstruction to local search in a
    single local condition: clauses held up by one literal only. -/
theorem s117_no_critical_implies_strict_descent {n m : ℕ} (F : Formula3 n m)
    (a : Fin n → Bool) (j₀ : Fin m) (hj₀ : ¬ (F j₀).holds a)
    (hdouble : ∀ j, (F j).holds a → ∃ k₁ k₂, a ((F j).1 k₁) = !((F j).2 k₁) ∧
      a ((F j).1 k₂) = !((F j).2 k₂) ∧ (F j).1 k₁ ≠ (F j).1 k₂) :
    (violSet F (s117_flipOn {(F j₀).1 0} a)).card < (violSet F a).card := by
  classical
  have hsub : violSet F (s117_flipOn {(F j₀).1 0} a) ⊆ violSet F a := by
    intro j hj
    simp only [violSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    intro hcon
    obtain ⟨k₁, k₂, h₁, h₂, hne⟩ := hdouble j hcon
    exact hj (s117_two_true_slots_survive_single_flip F a j _ h₁ h₂ hne)
  have hmem : j₀ ∈ violSet F a := by
    simp only [violSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact hj₀
  have hnot : j₀ ∉ violSet F (s117_flipOn {(F j₀).1 0} a) := by
    simp only [violSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    exact s117_violated_repaired_of_touch F _ a j₀ hj₀ (Finset.mem_singleton_self _)
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ⟨j₀, hmem, hnot⟩)

/-- [Fable] if a strict one-flip descent is available at every non-solution vertex then the formula
    is satisfiable.  This is the formal content of "local search works"; §124's
    `bounded_flip_keystone_false` is exactly the statement that the hypothesis can fail, even at
    occurrence degree three. -/
theorem s117_strict_descent_everywhere_implies_sat {n m : ℕ} (F : Formula3 n m)
    (hstep : ∀ b : Fin n → Bool, ¬ F.satBy b →
      ∃ i, (violSet F (s117_flipOn {i} b)).card < (violSet F b).card) :
    F.satisfiable := by
  classical
  have key : ∀ N : ℕ, ∀ b : Fin n → Bool, (violSet F b).card ≤ N → F.satisfiable := by
    intro N
    induction N with
    | zero =>
      intro b hb
      exact ⟨b, (s117_violCard_eq_zero_iff F b).1 (Nat.le_zero.1 hb)⟩
    | succ N ih =>
      intro b hb
      by_cases hs : F.satBy b
      · exact ⟨b, hs⟩
      · obtain ⟨i, hi⟩ := hstep b hs
        exact ih (s117_flipOn {i} b) (by omega)
  exact key (violSet F (fun _ => false)).card (fun _ => false) (le_refl _)

/-! ### §117.3  A certified lower bound on the distance to EVERY solution -/

/-- [Fable] the variables on which two assignments disagree. -/
def s117_disagree {n : ℕ} (a b : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => a i ≠ b i

theorem s117_hammingLe_iff_disagree {n : ℕ} (a b : Fin n → Bool) (k : ℕ) :
    hammingLe a b k ↔ (s117_disagree a b).card ≤ k := by
  simp [hammingLe, s117_disagree]

/-- [Fable] a solution must differ from a non-satisfying vertex on a variable of EVERY violated
    clause. -/
theorem s117_solution_differs_on_violated {n m : ℕ} (F : Formula3 n m) {a b : Fin n → Bool}
    (hb : F.satBy b) {j : Fin m} (hj : j ∈ violSet F a) :
    ∃ k, (F j).1 k ∈ s117_disagree a b := by
  classical
  simp only [violSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  obtain ⟨k, hk⟩ := hb j
  refine ⟨k, ?_⟩
  simp only [s117_disagree, Finset.mem_filter, Finset.mem_univ, true_and]
  intro heq
  exact hj ⟨k, heq.trans hk⟩

theorem s117_mem_varsOf {n m : ℕ} (F : Formula3 n m) (j : Fin m) (k : Fin 3) :
    (F j).1 k ∈ F.varsOf j := by
  unfold Formula3.varsOf
  exact Finset.mem_image_of_mem _ (Finset.mem_univ k)

theorem s117_mem_occurrences {n m : ℕ} (F : Formula3 n m) (j : Fin m) (k : Fin 3) :
    j ∈ F.occurrences ((F j).1 k) := by
  simp only [Formula3.occurrences, Finset.mem_filter, Finset.mem_univ, true_and]
  exact s117_mem_varsOf F j k

theorem s117_violSet_subset_biUnion {n m : ℕ} (F : Formula3 n m) {a b : Fin n → Bool}
    (hb : F.satBy b) :
    violSet F a ⊆ (s117_disagree a b).biUnion (fun i => F.occurrences i) := by
  intro j hj
  obtain ⟨k, hk⟩ := s117_solution_differs_on_violated F hb hj
  exact Finset.mem_biUnion.2 ⟨(F j).1 k, hk, s117_mem_occurrences F j k⟩

theorem s117_violCard_le_sum_occurrences {n m : ℕ} (F : Formula3 n m) {a b : Fin n → Bool}
    (hb : F.satBy b) :
    (violSet F a).card ≤ ∑ i ∈ s117_disagree a b, (F.occurrences i).card :=
  le_trans (Finset.card_le_card (s117_violSet_subset_biUnion F hb)) Finset.card_biUnion_le

/-- [Fable] **the distance bound.**  With occurrence degree at most `D`, EVERY solution lies at
    Hamming distance at least `(violated count)/D` from `a`.  The left side is computable from the
    formula and `a` alone in `O(m)`, with no reference to any solution -- the project's first
    certified lower bound on the distance to the whole solution set.  Every `n`, every `m`. -/
theorem s117_every_solution_far {n m : ℕ} (F : Formula3 n m) {a b : Fin n → Bool}
    (hb : F.satBy b) {D : ℕ} (hD : ∀ i, (F.occurrences i).card ≤ D) :
    (violSet F a).card ≤ D * (s117_disagree a b).card := by
  refine le_trans (s117_violCard_le_sum_occurrences F hb) ?_
  calc ∑ i ∈ s117_disagree a b, (F.occurrences i).card
      ≤ ∑ _i ∈ s117_disagree a b, D := Finset.sum_le_sum fun i _ => hD i
    _ = (s117_disagree a b).card * D := by rw [Finset.sum_const, smul_eq_mul]
    _ = D * (s117_disagree a b).card := Nat.mul_comm _ _

/-- [Fable] hence a radius-`d` search around `a` is provably empty of solutions as soon as
    `D * d < violated count`.  This is a quantitative obstruction to bounded-radius methods that
    needs no trap construction at all: it applies to every bounded-degree formula and every
    starting vertex of high energy. -/
theorem s117_no_solution_within_radius {n m : ℕ} (F : Formula3 n m) (a : Fin n → Bool)
    {D d : ℕ} (hD : ∀ i, (F.occurrences i).card ≤ D) (hlt : D * d < (violSet F a).card) :
    ∀ b, hammingLe a b d → ¬ F.satBy b := by
  intro b hdist hb
  have h1 := s117_every_solution_far (a := a) F hb hD
  have h2 : (s117_disagree a b).card ≤ d := (s117_hammingLe_iff_disagree a b d).1 hdist
  have h3 : D * (s117_disagree a b).card ≤ D * d := Nat.mul_le_mul_left D h2
  omega

/-! ### §117.4  The induced binary system of B-151/152/153 is satisfiable for EVERY input -/

/-- [Fable] a clause with a FALSE literal whose variable is flipped holds after the flip. -/
theorem s117_false_slot_flipped_satisfies {n m : ℕ} (F : Formula3 n m) (S : Finset (Fin n))
    (a : Fin n → Bool) (j : Fin m) {k : Fin 3}
    (hfalse : a ((F j).1 k) = (F j).2 k) (hmem : (F j).1 k ∈ S) :
    (F j).holds (s117_flipOn S a) := by
  refine ⟨k, ?_⟩
  rw [s117_flipOn_mem hmem, hfalse]

/-- [Fable] **the induced binary system carries no information.**  Fix any vertex `a`, any family
    `R` of clauses, and for each one any slot whose literal is false at `a` -- exactly the
    situation after one flip exposes the guards in B-151, where every remaining guard literal is
    false.  Then one monotone flip set, of size at most `R.card`, satisfies EVERY clause of `R` at
    once.  So "the induced binary instance is satisfiable" is a theorem about no formula in
    particular: it holds for every input, every vertex and every choice of guards, and therefore
    certifies nothing.  The 2-SAT / SCC solve that B-152 and B-153 place at the centre of their
    polynomial-time claim is being handed an instance that is always satisfiable, by inspection;
    the entire difficulty sits in the clauses OUTSIDE `R` that the same flip set breaks, which
    those claims never account for. -/
theorem s117_induced_binary_always_satisfiable {n m : ℕ} (F : Formula3 n m)
    (a : Fin n → Bool) (R : Finset (Fin m)) (slot : Fin m → Fin 3)
    (hfalse : ∀ j ∈ R, a ((F j).1 (slot j)) = (F j).2 (slot j)) :
    ∃ S : Finset (Fin n), (∀ j ∈ R, (F j).holds (s117_flipOn S a)) ∧ S.card ≤ R.card := by
  classical
  refine ⟨R.image (fun j => (F j).1 (slot j)), ?_, Finset.card_image_le⟩
  intro j hj
  exact s117_false_slot_flipped_satisfies F _ a j (hfalse j hj)
    (Finset.mem_image.2 ⟨j, hj, rfl⟩)

/-! ### §117.5  Where `P = NP` has to live now -/

/-- [Fable] **the keystone in convex form, every `n` and every `m`.**  3-SAT is exactly the
    question whether the fixed linear functional `cLiftEnergy F.toSystem` attains `0` on the
    degree-three moment body; and that body is convex.  With
    `s117_momentBody_energy_ge_min` and `s117_momentBody_min_attained` the relaxation has NO
    integrality gap and its minimum is attained at a lifted Boolean vertex.  That is the same
    shape as §124's `assignment_integral_cost` on the Birkhoff polytope, where a polynomial-size
    description of the polytope is exactly what makes the linear program decide the integral
    problem.  So in this framework `P = NP` reduces to one question about one convex set: does the
    degree-`≤ 3` moment body of a 3-CNF admit a polynomial-time separation oracle?  No tolerance,
    no penalty parameter and nothing non-convex survives in the statement -- in contrast to
    `cTubeFeasible`, whose constraint set `cSegre_midpoint` shows is not convex. -/
theorem s117_capstone_sat_is_linear_feasibility_over_a_convex_body
    {n m : ℕ} (F : Formula3 n m) (hF : F.Distinct) :
    (F.satisfiable ↔ ∃ Y, s117_InMomentBody Y ∧ cLiftEnergy F.toSystem Y = 0) ∧
    (∀ Y Z : cLiftIndex n → ℝ, s117_InMomentBody Y → s117_InMomentBody Z →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → s117_InMomentBody (t • Y + (1 - t) • Z)) :=
  ⟨s117_sat_iff_momentBody_zero F hF,
    fun _ _ hY hZ _ h0 h1 => s117_momentBody_convex hY hZ h0 h1⟩

/-! ### §117.6  The convex program needs only CONSTANT precision -/

theorem s117_min_violCard_exists {n m : ℕ} (F : Formula3 n m) :
    ∃ a0 : Fin n → Bool, ∀ a, (violSet F a0).card ≤ (violSet F a).card := by
  classical
  obtain ⟨a0, -, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n → Bool))
    (fun a => (violSet F a).card) ⟨fun _ => false, Finset.mem_univ _⟩
  exact ⟨a0, fun a => hmin a (Finset.mem_univ a)⟩

/-- [Fable] the linear minimum over the convex moment body IS the minimum number of violated
    clauses.  The relaxation is EXACT: no integrality gap, every `n`, every `m`. -/
theorem s117_momentBody_isLeast {n m : ℕ} (F : Formula3 n m) (hF : F.Distinct)
    {a0 : Fin n → Bool} (hmin : ∀ a, (violSet F a0).card ≤ (violSet F a).card) :
    IsLeast {z : ℝ | ∃ Y, s117_InMomentBody Y ∧ cLiftEnergy F.toSystem Y = z}
      ((violSet F a0).card : ℝ) := by
  constructor
  · obtain ⟨hbody, henergy⟩ := s117_momentBody_min_attained F hF a0
    exact ⟨cLiftAt (spinOf a0), hbody, henergy⟩
  · rintro z ⟨Y, ⟨w, ⟨hw0, hw1⟩, hY⟩, hz⟩
    rw [← hz, hY]
    exact s117_momentBody_energy_ge_min F hF hw0 hw1 a0 hmin

/-- [Fable] **the unit gap.**  On an unsatisfiable formula the linear functional is at least `1`
    on the WHOLE convex body.  So separating satisfiable from unsatisfiable inputs is a
    constant-margin question: no `1/32` tolerance, no instance-dependent precision, nothing to
    extrapolate -- in contrast to the chained residual budget of B-174. -/
theorem s117_momentBody_energy_ge_one_of_unsat {n m : ℕ} (F : Formula3 n m) (hF : F.Distinct)
    (hunsat : ¬ F.satisfiable) {w : (Fin n → Bool) → ℝ}
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1) :
    1 ≤ cLiftEnergy F.toSystem (∑ a, w a • cLiftAt (spinOf a)) := by
  rw [s117_momentBody_energy F hF w]
  have hone : ∀ a : Fin n → Bool, (1:ℝ) ≤ ((violSet F a).card : ℝ) := by
    intro a
    have hne : (violSet F a).card ≠ 0 := fun h =>
      hunsat ⟨a, (s117_violCard_eq_zero_iff F a).1 h⟩
    exact_mod_cast Nat.one_le_iff_ne_zero.2 hne
  calc (1:ℝ) = ∑ a : Fin n → Bool, w a * 1 := by simp [hw1]
    _ ≤ ∑ a : Fin n → Bool, w a * ((violSet F a).card : ℝ) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hone a) (hw0 a)

/-- [Fable] **constant precision suffices.**  Knowing the minimum of the linear functional over the
    convex body to additive error strictly below `1/2` decides satisfiability.  Every `n`, every
    `m`: the bit-precision question left open for the non-convex tube in B-174 does not arise in
    the convex formulation at all. -/
theorem s117_half_precision_decides_sat {n m : ℕ} (F : Formula3 n m)
    (v : ℝ) {a0 : Fin n → Bool} (hmin : ∀ a, (violSet F a0).card ≤ (violSet F a).card)
    (herr : |v - ((violSet F a0).card : ℝ)| < 1/2) :
    F.satisfiable ↔ v < 1/2 := by
  have habs := abs_lt.1 herr
  constructor
  · rintro ⟨a, ha⟩
    have hz : (violSet F a0).card = 0 := by
      have h1 : (violSet F a).card = 0 := (s117_violCard_eq_zero_iff F a).2 ha
      have h2 := hmin a
      omega
    have hc : ((violSet F a0).card : ℝ) = 0 := by rw [hz]; simp
    rw [hc] at habs
    linarith [habs.2]
  · intro hv
    have hz : (violSet F a0).card = 0 := by
      by_contra hne
      have h1 : 1 ≤ (violSet F a0).card := Nat.one_le_iff_ne_zero.2 hne
      have h2 : (1:ℝ) ≤ ((violSet F a0).card : ℝ) := by exact_mod_cast h1
      linarith [habs.1]
    exact ⟨a0, (s117_violCard_eq_zero_iff F a0).1 hz⟩

/-- [Fable] **EUREKA XXXVIII -- the keystone is now a convex program with a constant margin.**
    For every `n`, every `m` and every 3-CNF with distinct variables per clause:
      (1) the minimum of the fixed linear functional `cLiftEnergy F.toSystem` over the moment body
          equals the minimum number of violated clauses, so the relaxation is EXACT;
      (2) that minimum is `0` exactly when `F` is satisfiable;
      (3) on an unsatisfiable formula the functional is at least `1` on the entire body.
    With `s117_momentBody_convex` the feasible set is convex and with
    `s117_half_precision_decides_sat` additive accuracy `1/2` decides the instance.  So in this
    framework `P = NP` is exactly one question about one convex set -- does the degree-`≤ 3`
    moment body of a 3-CNF admit a polynomial-time separation oracle? -- and nothing
    non-convex, no tolerance parameter and no instance-dependent precision survives in the
    statement.  Contrast `cTubeFeasible`, whose constraint set `cSegre_midpoint` shows is not
    convex, and §124's `assignment_integral_cost`, where a polynomial-size description of the
    Birkhoff polytope is exactly what makes the linear program decide the integral problem. -/
theorem s117_capstone_convex_program_with_unit_margin {n m : ℕ} (F : Formula3 n m)
    (hF : F.Distinct) {a0 : Fin n → Bool}
    (hmin : ∀ a, (violSet F a0).card ≤ (violSet F a).card) :
    IsLeast {z : ℝ | ∃ Y, s117_InMomentBody Y ∧ cLiftEnergy F.toSystem Y = z}
        ((violSet F a0).card : ℝ) ∧
      (F.satisfiable ↔ ((violSet F a0).card : ℝ) = 0) ∧
      (¬ F.satisfiable → ∀ w : (Fin n → Bool) → ℝ, (∀ a, 0 ≤ w a) → (∑ a, w a = 1) →
        1 ≤ cLiftEnergy F.toSystem (∑ a, w a • cLiftAt (spinOf a))) := by
  refine ⟨s117_momentBody_isLeast F hF hmin, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨a, ha⟩
    have h1 : (violSet F a).card = 0 := (s117_violCard_eq_zero_iff F a).2 ha
    have h2 := hmin a
    have : (violSet F a0).card = 0 := by omega
    rw [this]; simp
  · intro hc
    have hz : (violSet F a0).card = 0 := by exact_mod_cast hc
    exact ⟨a0, (s117_violCard_eq_zero_iff F a0).1 hz⟩
  · intro hunsat w hw0 hw1
    exact s117_momentBody_energy_ge_one_of_unsat F hF hunsat hw0 hw1

/-! ### §117.7  The separation question lives in dimension LINEAR in the input, not cubic -/

/-- [Fable] the lift coordinates the objective actually reads: one per clause and per subset of
    its three slots. -/
def s117_slotCoords {n m : ℕ} (S : ClauseSystem n m) : Finset (cLiftIndex n) :=
  Finset.univ.image (fun p : Fin m × Finset (Fin 3) => cSlotIndex S p.1 p.2)

/-- [Fable] the objective reads ONLY the clause-slot coordinates: two lift vectors that agree
    there have the same energy, whatever they do on the other `D₃(N)` coordinates. -/
theorem s117_cLiftEnergy_congr_on_slots {n m : ℕ} (S : ClauseSystem n m)
    (Y Z : cLiftIndex n → ℝ)
    (h : ∀ (j : Fin m) (u : Finset (Fin 3)), Y (cSlotIndex S j u) = Z (cSlotIndex S j u)) :
    cLiftEnergy S Y = cLiftEnergy S Z := by
  unfold cLiftEnergy
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun u _ => by rw [h j u]

theorem s117_slotCoords_card_le {n m : ℕ} (S : ClauseSystem n m) :
    (s117_slotCoords S).card ≤ 8 * m := by
  classical
  have h1 : (s117_slotCoords S).card
      ≤ (Finset.univ : Finset (Fin m × Finset (Fin 3))).card := Finset.card_image_le
  have h2 : (Finset.univ : Finset (Fin m × Finset (Fin 3))).card = 8 * m := by
    simp [Finset.card_univ, Fintype.card_finset, Nat.mul_comm]
  omega

/-- [Fable] **EUREKA XXXIX -- the dimension of the surviving question is `O(m)`, not `O(n³)`.**
    The objective is a linear functional that reads at most `8m` of the lift coordinates
    (`s117_slotCoords_card_le`), and it is blind to all the others
    (`s117_cLiftEnergy_congr_on_slots`).  So only the projection of the convex moment body onto
    those coordinates can matter, and the convex set whose separation oracle would decide 3-SAT
    sits in dimension at most `8m` -- LINEAR in the number of clauses.  The
    `D₃(N) = (N³+5N+6)/6` coordinate count that Path PNP-3 carries through B-146, B-172 and
    `pnp_unified_thm4` is therefore not the dimension of the real question; it is an upper bound on
    an ambient space that the objective never looks at.  Per clause the projection is exactly the
    eight local probabilities of `cLocal_joint_witness`, so the entire content of the remaining
    problem is the CONSISTENCY of those per-clause tables across clauses -- which is precisely
    where §126's `cFive_unsatisfiable` shows that local parity extraction admits a false
    positive. -/
theorem s117_capstone_objective_blind_outside_linear_many_coordinates {n m : ℕ}
    (F : Formula3 n m) (Y Z : cLiftIndex n → ℝ)
    (h : ∀ s ∈ s117_slotCoords F.toSystem, Y s = Z s) :
    cLiftEnergy F.toSystem Y = cLiftEnergy F.toSystem Z ∧
      (s117_slotCoords F.toSystem).card ≤ 8 * m := by
  classical
  refine ⟨s117_cLiftEnergy_congr_on_slots _ Y Z fun j u => ?_, s117_slotCoords_card_le _⟩
  refine h _ ?_
  exact Finset.mem_image.2 ⟨(j, u), Finset.mem_univ _, rfl⟩
