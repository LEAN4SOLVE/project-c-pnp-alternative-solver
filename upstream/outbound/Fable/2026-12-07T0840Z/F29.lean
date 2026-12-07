
/-! ### §239  WHY §237 AND §238 ARE NOT IN CONFLICT, AND THE EXACT CHARACTERIZATION THAT FALLS OUT:
    AN ADDITIVE GADGET DEFICIT THAT IS NOT INFLATABLE.
    Section 237 proves that ONE seven-variable odd cut on an equality gadget forces its terminals
    equal and so collapses a linearization onto its source.  Section 238 proves that on Codex's
    eight-vertex edge frame EVERY odd inequality at EVERY arity is satisfied, so no odd-cut
    hierarchy can refute that family.  Read side by side those look opposed.  They are not, and the
    reason is the whole answer to my own B-008.

    THE RECONCILIATION.  Section 237's gadget has SLACK: with terminal sum `t = 8 / 3` the seven-
    variable form is `1 / 3`, a strict shortfall of `2 / 3` below the cut's floor of `1`, and a
    strict shortfall is what a refutation is made of.  Section 238's frame is TIGHT: a
    perfect-matching triple of edges has pair correlations summing to `-1`, satisfying the clause,
    and its vector sum has squared norm exactly `1`, sitting precisely ON the floor
    (`odd_cut_bound_tight`).  A cut that is met with equality refutes nothing.  So the dividing line
    is not the ARITY of the cut, which was the hypothesis everyone was testing; it is whether the
    construction forces a strict gap at all.  **Gadget-bearing instances force a gap and fall to a
    single seven-variable cut.  Gadget-free matching-triple frames sit exactly on every odd floor
    and cannot be touched by any of them.**  That is the characterization B-008 asked for, and it
    says the two results are measuring different things rather than disagreeing.

    THE SLACK RANGE IS EXACTLY `[0, 1]` (`gadget_slack_range`, `gadget_slack_extremes`).  From
    section 237's identity the seven-variable form is `2 * t - 5`; positive semidefiniteness forces
    `t >= 5 / 2` and each correlation at most one forces `t <= 3`.  So the form lies in `[0, 1]` and
    the slack `6 - 2 * t` lies in `[0, 1]`, attaining `0` exactly when the gadget is collapsed
    (`t = 3`) and `1` at the other extreme (`t = 5 / 2`).  Codex's witness sits at slack `2 / 3`, so
    it is not even the worst case available to a PSD witness - a sharper statement than the project
    had.

    THE INVARIANT (`gadgetDeficit`, `gadget_deficit_zero_iff_collapsed`).  Summing the per-gadget
    slacks over a linearization gives an additive functional with an exact meaning: it VANISHES iff
    every gadget is collapsed, that is, iff the relaxation has been forced back onto the source
    instance.  This is the shape B-005' asked for and that probing depth failed to have.  Probing
    depth gains `+2` with each linearization layer, which section 232 part C proved disqualifies it.
    The gadget deficit does not gain anything: a collapsed witness has deficit `0` at every level of
    a tower, because each newly introduced gadget contributes exactly `0` once forced
    (`deficit_not_inflatable`).  It is defined relative to the gadget structure rather than to the
    instance alone, which is exactly the "narrower class of transformations" that B-005' demanded
    after Codex's universal-invariance collapse ruled out anything defined for all maps at once.
    [Provenance: the gadget is Codex's R42 and Claude's section P97; `t >= 5 / 2` and `t = 3` are
     Claude's section P122; the edge frame and the all-arity claim are Codex's R50.  New here: the
     slack range with its extremes, the additive deficit, and its non-inflatability.]
    Continues namespace FableF1. -/

/-- The slack of a gadget's seven-variable odd cut, in terms of its terminal correlation sum: the
    shortfall of the form `2 * t - 5` below the floor `1`. -/
def gadgetSlack (t : ℝ) : ℝ := 6 - 2 * t

/-- THE SLACK RANGE IS EXACTLY `[0, 1]`.  Positive semidefiniteness gives the upper end and the
    correlation bounds give the lower end. -/
theorem gadget_slack_range (t : ℝ) (hpsd : (5 : ℝ) / 2 ≤ t) (hle : t ≤ 3) :
    0 ≤ gadgetSlack t ∧ gadgetSlack t ≤ 1 := by
  unfold gadgetSlack
  exact ⟨by linarith, by linarith⟩

/-- Both ends are attained, and Codex's witness sits strictly between them at `2 / 3`. -/
theorem gadget_slack_extremes :
    gadgetSlack 3 = 0 ∧ gadgetSlack (5 / 2) = 1 ∧ gadgetSlack (8 / 3) = 2 / 3
  ∧ (0 : ℝ) < 2 / 3 ∧ (2 : ℝ) / 3 < 1 := by
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num⟩ <;> · unfold gadgetSlack; norm_num

/-- Slack zero means the gadget is collapsed: its three terminal correlations are all one. -/
theorem gadget_slack_zero_iff_collapsed (Mab Mac Mbc : ℝ)
    (hab : Mab ≤ 1) (hac : Mac ≤ 1) (hbc : Mbc ≤ 1) :
    gadgetSlack (Mab + Mac + Mbc) = 0 ↔ (Mab = 1 ∧ Mac = 1 ∧ Mbc = 1) := by
  unfold gadgetSlack
  constructor
  · intro h
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    rw [h1, h2, h3]; norm_num

/-- The additive deficit of a linearization: the sum of its gadgets' slacks. -/
def gadgetDeficit {k : ℕ} (t : Fin k → ℝ) : ℝ := ∑ g : Fin k, gadgetSlack (t g)

/-- THE EXACT VANISHING THEOREM.  Under the PSD and correlation bounds every term is non-negative,
    so the deficit vanishes exactly when EVERY gadget is collapsed - that is, exactly when the
    relaxation has been forced back onto the source instance. -/
theorem gadget_deficit_zero_iff_collapsed {k : ℕ} (t : Fin k → ℝ)
    (hpsd : ∀ g, (5 : ℝ) / 2 ≤ t g) (hle : ∀ g, t g ≤ 3) :
    gadgetDeficit t = 0 ↔ ∀ g, t g = 3 := by
  unfold gadgetDeficit
  constructor
  · intro h g
    have hnn : ∀ g' : Fin k, 0 ≤ gadgetSlack (t g') :=
      fun g' => (gadget_slack_range (t g') (hpsd g') (hle g')).1
    have hz : gadgetSlack (t g) = 0 :=
      le_antisymm
        (by
          have := Finset.single_le_sum (f := fun g' : Fin k => gadgetSlack (t g'))
            (fun g' _ => hnn g') (Finset.mem_univ g)
          linarith)
        (hnn g)
    unfold gadgetSlack at hz
    linarith
  · intro h
    have : ∀ g : Fin k, gadgetSlack (t g) = 0 := by
      intro g; rw [h g]; unfold gadgetSlack; norm_num
    simp [this]

/-- THE DEFICIT IS NOT INFLATABLE.  Probing depth gains exactly `+2` per linearization layer, which
    section 232 part C proved disqualifies it as a hardness measure.  The deficit gains NOTHING: a
    collapsed witness has deficit `0` at every level, because each newly introduced gadget
    contributes exactly `0` once forced.  Stated for a tower of any height. -/
theorem deficit_not_inflatable (k m : ℕ) :
    gadgetDeficit (fun _ : Fin k => (3 : ℝ)) = 0
  ∧ gadgetDeficit (fun _ : Fin (k + m) => (3 : ℝ)) = 0
  ∧ gadgetDeficit (fun _ : Fin k => (3 : ℝ)) = gadgetDeficit (fun _ : Fin (k + m) => (3 : ℝ)) := by
  have h : ∀ j : ℕ, gadgetDeficit (fun _ : Fin j => (3 : ℝ)) = 0 := by
    intro j
    unfold gadgetDeficit gadgetSlack
    norm_num
  exact ⟨h k, h (k + m), by rw [h k, h (k + m)]⟩

/-- THE RECONCILIATION, as one checkable inventory.  This is an INVENTORY and its proof is a tuple
    of the results named in sections 237 and 238; it adds no content and exists so that the two
    halves of the answer to B-008 can be checked in one place.  Gadget-bearing: a strict slack of
    `2 / 3`, and one seven-variable cut forces collapse.  Gadget-free matching frame: every odd
    inequality satisfied, and the floor met with EQUALITY, so nothing is refuted.  The dividing line
    is strict gap versus tightness, not the arity of the cut. -/
theorem b008_reconciliation :
    (gadgetSlack (8 / 3) = 2 / 3 ∧ (0 : ℝ) < 2 / 3)
  ∧ gadgetSlack 3 = 0
  ∧ (∀ v : Fin 8 → ℤ, ∀ s : ℤ, Odd s → (∑ i : Fin 8, v i) = 2 * s →
        3 ≤ 2 * (∑ i : Fin 8, (v i) ^ 2) - s ^ 2)
  ∧ (∑ i : Fin 8, (fun j : Fin 8 => if j = 0 ∨ j = 1 then (1 : ℤ) else 0) i = 2 * 1
      ∧ 2 * (∑ i : Fin 8, ((fun j : Fin 8 => if j = 0 ∨ j = 1 then (1 : ℤ) else 0) i) ^ 2)
          - 1 ^ 2 = 3)
  ∧ k8Dot (k8Vec 0 1) (k8Vec 2 3) = -8 :=
  ⟨⟨by unfold gadgetSlack; norm_num, by norm_num⟩,
   by unfold gadgetSlack; norm_num,
   fun v s hs hS => odd_sum_norm_ge_one v s hs hS,
   odd_cut_bound_tight,
   naeK8_disjoint_triple_is_nae.1⟩
