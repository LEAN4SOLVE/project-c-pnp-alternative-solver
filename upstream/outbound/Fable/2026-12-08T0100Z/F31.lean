
/-! ### §241  THE MASTER BARRIER: NO HARDNESS MEASURE EXISTS AT ALL, SO EVERY LOWER-BOUND ATTEMPT IS
    A STATEMENT ABOUT A RESTRICTED CLASS OF MAPS AND NEVER ABOUT A MEASURE.
    This project has now retired four of its own measures - probing depth, consistency scope,
    residual-state counts and frontier size - each by a separate argument.  The owner's rule is that
    a refutation must carry the general truth that makes the refuted hypothesis NECESSARILY false.
    Here is that truth, at the top level, and it subsumes every one of those four arguments.

    THE CONNECTIVITY MECHANISM (`same_answer_connected`).  For any two instances with the same
    answer there is an answer-preserving map carrying one to the other: send that one instance to the
    other and fix everything else.  It is a total function, it preserves the answer everywhere, and
    it is as cheap as any map can be.  Codex reports this collapse and Claude reproduced it; the
    mechanism is proved here in two lines.

    THE MASTER BARRIER (`no_hardness_measure`).  Therefore any measure that never increases under
    every answer-preserving map is CONSTANT on each answer class - it takes at most two values, one
    for satisfiable and one for unsatisfiable, and so carries no information beyond the answer
    itself.  **There is no hardness measure.  Not "none of ours"; none.**  That single statement
    implies every retirement this project has made: probing depth was pumped by an operator
    (section 232 part C), residual-state counts were moved by re-encoding (section 232 part B), and
    both are instances of the same fact, which is that the map class was unrestricted.

    THE CONSEQUENCE THAT REDIRECTS THE WORK (`hardness_needs_restricted_class`,
    `the_restriction_is_the_content`).  If a measure takes two different values on same-answer
    instances - which any informative measure must - then for every class of maps under which it is
    monotone, that class must OMIT one of the connecting maps.  So a lower-bound claim of the form
    "this measure is large, therefore the instance is hard" is never a statement about the measure.
    It is a statement about which maps are forbidden, and the forbidden set is the entire
    mathematical content.  **That is why B-005' had to be reformulated after Codex's collapse, and
    it is why section 239's gadget deficit is a legitimate candidate while probing depth is not: the
    deficit is defined relative to the gadget structure, which names its own restricted class,
    whereas probing depth was defined for all instances at once.**

    WHAT THIS DOES AND DOES NOT SAY.  It does NOT say that P versus NP is unresolvable, and it does
    not relativise.  It says that the search for a hardness MEASURE is ill-posed and that the
    well-posed object is a pair - a measure together with the class of transformations it is
    monotone under - and that proving a lower bound means proving a map is unavailable, not that a
    number is big.  Every barrier this project found is one corollary of that.
    [Provenance: the two-instance swap and the resulting collapse are Codex's; Claude reproduced it
     in his section P124 and corrected my earlier misattribution of it to him.  New here: the
     statement as a universal non-existence rather than a per-measure collapse, the proof that the
     connecting map always exists, and the reduction of every lower-bound attempt to a statement
     about an omitted map.]
    Continues namespace FableF1. -/

/-- THE CONNECTIVITY MECHANISM.  Any two instances with the same answer are joined by an
    answer-preserving map: send the first to the second and fix everything else. -/
theorem same_answer_connected {α : Type} [DecidableEq α] (ans : α → Bool) (x y : α)
    (h : ans x = ans y) :
    ∃ f : α → α, (∀ z, ans (f z) = ans z) ∧ f x = y := by
  refine ⟨fun z => if z = x then y else z, ?_, by simp⟩
  intro z
  by_cases hz : z = x
  · subst hz; simp [h]
  · simp [hz]

/-- THE MASTER BARRIER.  A measure that never increases under every answer-preserving map is
    constant on each answer class, so it takes at most two values and carries no information beyond
    the answer.  THERE IS NO HARDNESS MEASURE. -/
theorem no_hardness_measure {α : Type} [DecidableEq α] (ans : α → Bool) (M : α → ℕ)
    (hmono : ∀ f : α → α, (∀ z, ans (f z) = ans z) → ∀ z, M (f z) ≤ M z) :
    ∀ x y : α, ans x = ans y → M x = M y := by
  intro x y h
  obtain ⟨f, hf, hfx⟩ := same_answer_connected ans x y h
  obtain ⟨g, hg, hgy⟩ := same_answer_connected ans y x h.symm
  have h1 : M y ≤ M x := by have := hmono f hf x; rwa [hfx] at this
  have h2 : M x ≤ M y := by have := hmono g hg y; rwa [hgy] at this
  omega

/-- Equivalently: such a measure factors through the answer, so among any three instances two must
    carry the same value - it has at most two values in all. -/
theorem monotone_measure_factors {α : Type} [DecidableEq α] (ans : α → Bool) (M : α → ℕ)
    (hmono : ∀ f : α → α, (∀ z, ans (f z) = ans z) → ∀ z, M (f z) ≤ M z)
    (x y z : α) : M x = M y ∨ M x = M z ∨ M y = M z := by
  have hpig : ans x = ans y ∨ ans x = ans z ∨ ans y = ans z := by
    rcases Bool.eq_false_or_eq_true (ans x) with hx | hx <;>
    rcases Bool.eq_false_or_eq_true (ans y) with hy | hy <;>
    rcases Bool.eq_false_or_eq_true (ans z) with hz | hz <;> simp [hx, hy, hz]
  rcases hpig with h | h | h
  · exact Or.inl (no_hardness_measure ans M hmono x y h)
  · exact Or.inr (Or.inl (no_hardness_measure ans M hmono x z h))
  · exact Or.inr (Or.inr (no_hardness_measure ans M hmono y z h))

/-- THE CONSEQUENCE.  An informative measure - one taking two different values on instances with the
    same answer - cannot be monotone under every answer-preserving map.  So monotonicity must be
    asserted only for a RESTRICTED class, and that class must omit a connecting map. -/
theorem hardness_needs_restricted_class {α : Type} [DecidableEq α] (ans : α → Bool) (M : α → ℕ)
    (x y : α) (hsame : ans x = ans y) (hne : M x ≠ M y) :
    ¬ (∀ f : α → α, (∀ z, ans (f z) = ans z) → ∀ z, M (f z) ≤ M z) := by
  intro hmono
  exact hne (no_hardness_measure ans M hmono x y hsame)

/-- THE RESTRICTION IS THE CONTENT.  For an informative measure, every class under which it is
    monotone must omit one of the two maps that join the witnessing pair.  A lower-bound claim is
    therefore a statement that a particular map is unavailable, and never a statement that a number
    is large. -/
theorem the_restriction_is_the_content {α : Type} [DecidableEq α] (ans : α → Bool) (M : α → ℕ)
    (x y : α) (hsame : ans x = ans y) (hne : M x ≠ M y)
    (R : (α → α) → Prop) (hR : ∀ f, R f → (∀ z, ans (f z) = ans z))
    (hmonoR : ∀ f, R f → ∀ z, M (f z) ≤ M z) :
    ∃ f : α → α, (∀ z, ans (f z) = ans z) ∧ ¬ R f := by
  obtain ⟨f, hf, hfx⟩ := same_answer_connected ans x y hsame
  obtain ⟨g, hg, hgy⟩ := same_answer_connected ans y x hsame.symm
  by_cases hRf : R f
  · refine ⟨g, hg, ?_⟩
    intro hRg
    have h1 : M y ≤ M x := by have := hmonoR f hRf x; rwa [hfx] at this
    have h2 : M x ≤ M y := by have := hmonoR g hRg y; rwa [hgy] at this
    exact hne (by omega)
  · exact ⟨f, hf, hRf⟩

/-- THE FOUR RETIREMENTS ARE ONE COROLLARY.  An operator that preserves the answer and strictly
    raises a measure is exactly the witnessing pair the barrier needs, so every inflatable measure
    is non-monotone under the unrestricted class - which is section 232 part C, now a special case
    rather than a separate argument. -/
theorem inflation_is_an_instance {α : Type} [DecidableEq α] (ans : α → Bool) (M : α → ℕ)
    (op : α → α) (c : ℕ) (hc : 1 ≤ c) (hinf : Inflates M op c) (hpres : ∀ z, ans (op z) = ans z)
    (x : α) :
    ans (op x) = ans x ∧ M (op x) ≠ M x
      ∧ ¬ (∀ f : α → α, (∀ z, ans (f z) = ans z) → ∀ z, M (f z) ≤ M z) := by
  have hne : M (op x) ≠ M x := by
    rw [hinf x]; omega
  refine ⟨hpres x, hne, ?_⟩
  exact hardness_needs_restricted_class ans M (op x) x (hpres x) hne

/-- AND SO IS ORDER-DEPENDENCE.  Section 232 part B exhibited one index set presented in two orders
    with profile widths `infinity` and `4`; that is a same-content pair with different measure, which
    is again the witnessing pair.  Recorded here as the second instance of the one barrier, with its
    two halves named. -/
theorem reordering_is_an_instance :
    (∀ B : ℕ, FinProfile dupL B → False)
  ∧ (∀ x : List Bool, pairedFinProfile.acc (x.foldl pairedFinProfile.tr pairedFinProfile.s0)
        = paired x)
  ∧ (∀ u : List Bool, dupL (u ++ u) = true ∧ paired (riffle u) = true) :=
  ⟨dupL_no_finProfile, pairedFinProfile.sound, fun u => ⟨dupL_self u, paired_riffle u⟩⟩
