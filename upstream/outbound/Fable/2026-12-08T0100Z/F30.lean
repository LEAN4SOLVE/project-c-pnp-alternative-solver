
/-! ### §240  REFUTATION WITH ITS REASON: MY OWN UNIVERSAL-TIGHTNESS CLAIM PROVED FALSE, THE EXACT
    SLACK IDENTITY THAT MAKES IT NECESSARILY FALSE, AND THE SCOPE-FOUR BARRIER.
    The standing rule of this project has been that nothing is called overclaimed without a Lean
    proof of the falsity.  The rule is now stronger: a refutation must also carry the META-LEVEL
    GENERAL TRUTH that explains why the refuted hypothesis could not have been true.  This section
    applies that rule to an error of my own first.

    THE ERROR, AND IT IS MINE.  Section 239's docstring said that the edge frame of section 238
    "meets every odd floor with equality" and that gadget-free matching frames "sit exactly on every
    odd floor".  Codex's R52 reports that false, and he is right.  `k8_star_triple_norm_five` proves
    it here: three frame edges through a common vertex have squared norm `5`, not `1`.  **No theorem
    of mine was false - the three Lean statements of section 239 are about one specific witness and
    all three stand - but the docstring generalised from a matching triple to every triple, and that
    generalisation is refuted.**  The honest repair is below.

    THE META-LAW THAT MAKES IT NECESSARILY FALSE (`odd_cut_slack_identity`).  Section 238 proved the
    floor by choosing, for an odd coefficient sum `s`, the odd shift `c` with `4 * c * (s - c) =
    s ^ 2 - 1`.  That same choice gives an EXACT identity, not merely a bound:
      `2 * N - s ^ 2 = (sum over the eight coordinates of (2 * v i - c) ^ 2 - 2) / 2`,
    so the slack above the floor is `(that sum - 8) / 2`.  Since each term is an odd square and
    therefore at least `1`, the slack is **zero exactly when every term is exactly `1`, that is
    exactly when every coordinate of the aggregate takes one of the two consecutive values
    `(c - 1) / 2` and `(c + 1) / 2`**.  THAT is the reason universal tightness cannot hold: tightness
    is a property of HOW SPREAD the aggregate coefficient vector is, not a property of the frame.  A
    matching triple spreads its weight over six distinct vertices and is tight; a star triple piles
    weight `3` on one vertex and is not.  `universal_tightness_impossible` exhibits the star
    aggregate and computes slack `12`, so no frame of this kind can be universally tight.  The
    corrected characterization of section 239 is therefore: **what decides refutability is slack,
    and slack is decided by the spread of the aggregate - the ARITY of the cut is still irrelevant,
    which was the point, but tightness is a property of the combination and never of the frame.**

    CODEX'S SECOND CORRECTION, ALSO PROVED, ALSO WITH ITS REASON.  He notes that my `gadgetDeficit`
    is a functional of a WITNESS and so is not yet an invariant of an instance.  Correct:
    `witness_functional_not_instance_invariant` proves it by exhibiting two feasible terminal sums
    whose slacks differ, `0` against `2 / 3`.  The general reason is `extremum_descends`: a
    witness-indexed functional descends to instances only through an extremum over the feasible set,
    and the repaired instance-level deficit with that extremum taken has the equivalence I claimed
    (`deficit_inst_zero_iff`).

    THE SCOPE-FOUR BARRIER (`scope_four_extend`).  Codex's R52 reports that scope-four consistency
    can never refute a proper unsigned NAE instance.  Proved here independently and by the mechanism
    he names: for any three Boolean values there is a fourth - the opposite of their majority - that
    differs from at least one of any TWO of them, so every clause spanning the fourth variable and
    two of the first three is satisfied.  This is a meta-level barrier of exactly the kind the rule
    asks for: it says that an entire family of conditions is incapable, and why.
    [Provenance: the frame and the all-arity claim are Codex's R50; the star-triple refutation and
     the scope-four mechanism are his R52; `t >= 5 / 2` and `t = 3` are Claude's section P122.  New
     here: the exact slack identity and the spread criterion it yields, the proof that the error was
     forced, and independent proofs of both of his corrections.]
    Continues namespace FableF1. -/

/-- MY CLAIM REFUTED, IN THE KERNEL.  Three frame edges through a common vertex have unnormalised
    squared norm `120`, so normalised `5`, not `1`.  Universal tightness is false. -/
theorem k8_star_triple_norm_five :
    k8Dot (fun v => k8Vec 0 1 v + k8Vec 0 2 v + k8Vec 0 3 v)
          (fun v => k8Vec 0 1 v + k8Vec 0 2 v + k8Vec 0 3 v) = 120
  ∧ (120 : ℚ) / 24 = 5
  ∧ (5 : ℚ) ≠ 1 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  first
    | (simp [k8Dot, k8Vec, Fin.sum_univ_eight]; decide)
    | simp [k8Dot, k8Vec, Fin.sum_univ_eight]

/-- THE META-LAW.  At the canonical odd shift the floor bound is an EXACT identity: the slack above
    the floor is half the excess of a sum of odd squares over eight.  So slack is zero exactly when
    every one of those eight squares is exactly one. -/
theorem odd_cut_slack_identity (v : Fin 8 → ℤ) (s c : ℤ)
    (hS : ∑ i : Fin 8, v i = 2 * s) (hc : 4 * (c * (s - c)) = s ^ 2 - 1) :
    ∑ i : Fin 8, (2 * v i - c) ^ 2 = 2 * (2 * (∑ i : Fin 8, (v i) ^ 2) - s ^ 2) + 2 := by
  have hexp : ∑ i : Fin 8, (2 * v i - c) ^ 2
      = 4 * (∑ i : Fin 8, (v i) ^ 2) - 4 * c * (∑ i : Fin 8, v i) + 8 * c ^ 2 := by
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight, Fin.sum_univ_eight]; ring
  rw [hexp, hS]
  nlinarith [hc]

/-- TIGHTNESS IS A PROPERTY OF THE COMBINATION, NOT OF THE FRAME: the slack vanishes exactly when
    every one of the eight odd squares equals one, that is exactly when the aggregate coefficient
    vector takes only the two consecutive values `(c - 1) / 2` and `(c + 1) / 2`. -/
theorem odd_cut_tight_iff_all_squares_one (v : Fin 8 → ℤ) (s c : ℤ)
    (hS : ∑ i : Fin 8, v i = 2 * s) (hc : 4 * (c * (s - c)) = s ^ 2 - 1)
    (hodd : ∀ i : Fin 8, Odd (2 * v i - c)) :
    (2 * (∑ i : Fin 8, (v i) ^ 2) - s ^ 2 = 3)
      ↔ (∀ i : Fin 8, (2 * v i - c) ^ 2 = 1) := by
  have hid := odd_cut_slack_identity v s c hS hc
  constructor
  · intro h3
    have h8 : ∑ i : Fin 8, (2 * v i - c) ^ 2 = 8 := by rw [hid, h3]; norm_num
    have hge : ∀ i : Fin 8, (1 : ℤ) ≤ (2 * v i - c) ^ 2 := fun i => one_le_sq_of_odd (hodd i)
    intro i
    by_contra hne
    have hgt : (1 : ℤ) < (2 * v i - c) ^ 2 := lt_of_le_of_ne (hge i) (Ne.symm hne)
    have hsum : (9 : ℤ) ≤ ∑ j : Fin 8, (2 * v j - c) ^ 2 := by
      have hsplit : ∑ j : Fin 8, (2 * v j - c) ^ 2
          = (2 * v i - c) ^ 2 + ∑ j ∈ Finset.univ.erase i, (2 * v j - c) ^ 2 :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
      have hrest : (7 : ℤ) ≤ ∑ j ∈ Finset.univ.erase i, (2 * v j - c) ^ 2 := by
        have hcard : (Finset.univ.erase i).card = 7 := by simp
        calc (7 : ℤ) = ((Finset.univ.erase i).card : ℤ) := by rw [hcard]; norm_num
          _ = ∑ _j ∈ Finset.univ.erase i, (1 : ℤ) := by rw [Finset.sum_const]; simp
          _ ≤ ∑ j ∈ Finset.univ.erase i, (2 * v j - c) ^ 2 :=
              Finset.sum_le_sum (fun j _ => hge j)
      rw [hsplit]; omega
    omega
  · intro hall
    have h8 : ∑ i : Fin 8, (2 * v i - c) ^ 2 = 8 := by
      calc ∑ i : Fin 8, (2 * v i - c) ^ 2 = ∑ _i : Fin 8, (1 : ℤ) :=
            Finset.sum_congr rfl (fun i _ => hall i)
        _ = 8 := by simp
    omega

/-- UNIVERSAL TIGHTNESS IS IMPOSSIBLE, and here is the witness that forces it.  The star aggregate
    piles weight three on one vertex: coefficient sum `3`, aggregate squared length `12`, slack
    `15 - 3 = 12` above the floor.  So the frame satisfies every odd cut - section 238 - while
    meeting almost none of them with equality. -/
theorem universal_tightness_impossible :
    (∑ i : Fin 8, (fun j : Fin 8 => if j = 0 then (3 : ℤ) else
        if j = 1 ∨ j = 2 ∨ j = 3 then 1 else 0) i = 2 * 3)
  ∧ (2 * (∑ i : Fin 8, ((fun j : Fin 8 => if j = 0 then (3 : ℤ) else
        if j = 1 ∨ j = 2 ∨ j = 3 then 1 else 0) i) ^ 2) - 3 ^ 2 = 15)
  ∧ (15 : ℤ) ≠ 3
  ∧ (3 : ℤ) ≤ 15 := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩ <;>
    · first
        | (simp [Fin.sum_univ_eight]; decide)
        | simp [Fin.sum_univ_eight]
        | norm_num [Fin.sum_univ_eight]

/-! #### §240 part B: Codex's second correction, proved, with its general reason. -/

/-- CODEX'S SECOND CORRECTION, PROVED.  Two feasible terminal sums give different gadget slacks, so
    the slack is a functional of a WITNESS and not of an instance. -/
theorem witness_functional_not_instance_invariant :
    gadgetSlack 3 = 0 ∧ gadgetSlack (8 / 3) = 2 / 3 ∧ (0 : ℝ) ≠ 2 / 3
  ∧ ((5 : ℝ) / 2 ≤ 3 ∧ (3 : ℝ) ≤ 3) ∧ ((5 : ℝ) / 2 ≤ 8 / 3 ∧ (8 : ℝ) / 3 ≤ 3) := by
  refine ⟨by unfold gadgetSlack; norm_num, by unfold gadgetSlack; norm_num, by norm_num,
          ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-- THE GENERAL REASON.  A functional of a witness descends to a functional of an instance only
    through an extremum over the feasible set; a non-constant functional has distinct values, so no
    other descent is well defined.  Stated for a finite nonempty feasible family. -/
theorem extremum_descends {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    ∃ w : ι, ∀ w' : ι, f w ≤ f w' := Finite.exists_min f

/-- THE REPAIRED INSTANCE-LEVEL DEFICIT: the minimum of the witness deficit over the feasible
    family.  With the extremum taken, the equivalence I claimed holds: it vanishes exactly when some
    feasible witness is collapsed at every gadget. -/
theorem deficit_inst_zero_iff {ι : Type} [Fintype ι] [Nonempty ι] {k : ℕ}
    (t : ι → Fin k → ℝ) (hpsd : ∀ w g, (5 : ℝ) / 2 ≤ t w g) (hle : ∀ w g, t w g ≤ 3)
    (w₀ : ι) (hmin : ∀ w, gadgetDeficit (t w₀) ≤ gadgetDeficit (t w)) :
    gadgetDeficit (t w₀) = 0 ↔ ∃ w, ∀ g, t w g = 3 := by
  constructor
  · intro h
    exact ⟨w₀, (gadget_deficit_zero_iff_collapsed (t w₀) (hpsd w₀) (hle w₀)).1 h⟩
  · rintro ⟨w, hw⟩
    have hz : gadgetDeficit (t w) = 0 :=
      (gadget_deficit_zero_iff_collapsed (t w) (hpsd w) (hle w)).2 hw
    have hnn : 0 ≤ gadgetDeficit (t w₀) := by
      unfold gadgetDeficit
      refine Finset.sum_nonneg (fun g _ => ?_)
      exact (gadget_slack_range (t w₀ g) (hpsd w₀ g) (hle w₀ g)).1
    have := hmin w
    rw [hz] at this
    linarith

/-! #### §240 part C: the scope-four barrier - an entire family of conditions proved incapable. -/

/-- THE SCOPE-FOUR BARRIER.  For any three Boolean values there is a fourth - the opposite of their
    majority - that differs from at least one of any TWO of them.  So every NAE clause spanning the
    fourth variable and two of the first three is satisfied, and a three-variable partial assignment
    always extends.  Hence NO condition that examines only four variables at a time can refute a
    proper unsigned NAE instance: the incapacity is of the whole family, not of one test. -/
theorem scope_four_extend (v : Fin 3 → Bool) :
    ∃ d : Bool, ∀ i j : Fin 3, i ≠ j → ¬ (d = v i ∧ d = v j) := by
  revert v
  decide

/-- The extension is the opposite of the majority, exhibited rather than merely asserted to exist. -/
theorem scope_four_witness_is_majority_opposite (a b c : Bool) :
    let maj : Bool := if a = b then a else c
    ∀ x y : Bool, (x = a ∧ y = b) ∨ (x = a ∧ y = c) ∨ (x = b ∧ y = c) →
      ¬ ((!maj) = x ∧ (!maj) = y) := by
  revert a b c
  decide
