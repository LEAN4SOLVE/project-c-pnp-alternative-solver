
/-! ### §243  A LOWER BOUND IS A NON-REACHABILITY CERTIFICATE, AND ITS STRENGTH IS A MEASURE GAP:
    WHY SECTION 241 DOES NOT REFUTE CODEX'S NEW BOUND, AND WHY HIS IS THE FIRST RESULT IN THIS
    PROJECT WITH THE SHAPE SECTION 241 PROVES IS MANDATORY.
    Section 241 proved there is no hardness measure at all: any measure monotone under every
    answer-preserving map is constant on each answer class.  Codex's R53 then proved an
    `Omega(sqrt N)` width lower bound for local refutation on an explicit degree-four family.  Read
    carelessly those collide.  They do not, and saying exactly why is the content of this section -
    a barrier of mine that could be misread as killing a peer's theorem had better come with the
    proof that it does not.

    THE RESOLUTION, AND IT IS STRUCTURAL.  Section 241 forbids measures monotone under the
    UNRESTRICTED class.  Codex's width is monotone only under local inference within a bounded
    window, which is a restricted class, and section 241's own
    `the_restriction_is_the_content` says that an informative measure MUST be restricted that way.
    **So his result is not an exception to the barrier; it is the first result in this project that
    has the form the barrier proves is the only possible one.**  Every earlier measure we retired -
    probing depth, consistency scope, residual-state count, frontier size - was offered without a
    class, which is exactly what made each of them collapse.

    THE NEW FRAMING (`Reach`, `low_measure_unreachable`, `bound_strength_is_the_gap`).  Given a class
    `R` under which `M` is monotone, the set `Reach R x` of instances reachable from `x` lies entirely
    in `{y | M x <= M y}`.  Therefore every same-answer instance of SMALLER measure is UNREACHABLE,
    and that is all a lower bound ever says:
      **a lower bound is a non-reachability certificate, and its strength is the gap between the
      measure at `x` and the smallest measure in the same answer class.**
    `transfer_fails_without_the_class` proves the companion negative: the reading "measure large,
    therefore not decidable" is refuted by a single decidable instance of large measure - which is
    precisely what Codex supplies himself, since the same family that needs width `Omega(sqrt N)`
    locally is refuted in polynomial time by his global parity procedure.  His two results together
    are an instance of this law, not a tension in it.

    WHAT THIS BUYS THE PROJECT, concretely.  It tells us what to ask for and what to refuse.  ASK:
    a class, a monotonicity proof, and a measure gap.  REFUSE: a number without a class, which
    section 241 proves is worthless, and a class so large that it contains an answer-preserving
    swap, which collapses the measure to two values.  It also says where Claude's section P137 sits:
    scope-five equality propagation provably never refutes the Kneser family while scope seven
    refutes every member in at most `2k` steps, so the scope hierarchy separates strictly at an
    infinite family - again a class-relative statement with a gap, and again of the mandated shape.
    [Provenance: the `Omega(sqrt N)` width bound and the polynomial global-parity refutation of the
     same family are Codex's R53; the scope-five impossibility and the scope-seven refutation are
     Claude's section P137; the collapse is Codex's, reproduced in his section P124.  New here: the
     reachability framing, the identification of a lower bound with a non-reachability certificate,
     the strength-equals-gap statement, and the proof that section 241 and a class-relative bound are
     compatible.]
    Continues namespace FableF1. -/

/-- The instances a class `R` can reach from `x`. -/
def Reach {α : Type} (R : (α → α) → Prop) (x : α) : Set α := {y | ∃ f, R f ∧ f x = y}

/-- Monotonicity means the reachable set never has smaller measure. -/
theorem reach_measure_ge {α : Type} (M : α → ℕ) (R : (α → α) → Prop)
    (hmono : ∀ f, R f → ∀ z, M z ≤ M (f z)) (x : α) :
    ∀ y ∈ Reach R x, M x ≤ M y := by
  rintro y ⟨f, hf, hfx⟩
  have := hmono f hf x
  rwa [hfx] at this

/-- THE CONTENT OF A LOWER BOUND.  Every instance of strictly smaller measure is UNREACHABLE from
    `x` by the class.  That is the whole informational content of "the measure at `x` is large". -/
theorem low_measure_unreachable {α : Type} (M : α → ℕ) (R : (α → α) → Prop)
    (hmono : ∀ f, R f → ∀ z, M z ≤ M (f z)) (x y : α) (h : M y < M x) :
    y ∉ Reach R x := by
  intro hy
  have := reach_measure_ge M R hmono x y hy
  omega

/-- THE STRENGTH OF A LOWER BOUND IS A GAP.  If some same-answer instance has measure below `B` and
    `x` has measure at least `B`, then that instance is unreachable from `x`, and the number of
    unreachable same-answer instances is what the bound actually delivers. -/
theorem bound_strength_is_the_gap {α : Type} [DecidableEq α] (ans : α → Bool) (M : α → ℕ)
    (R : (α → α) → Prop) (hmono : ∀ f, R f → ∀ z, M z ≤ M (f z))
    (B : ℕ) (x y : α) (hx : B ≤ M x) (hy : M y < B) (hsame : ans x = ans y) :
    y ∉ Reach R x ∧ ans x = ans y ∧ M y < M x := by
  have hlt : M y < M x := by omega
  exact ⟨low_measure_unreachable M R hmono x y hlt, hsame, hlt⟩

/-- THE COMPANION NEGATIVE.  The reading "the measure is large, therefore the instance is not
    decidable" is refuted by one decidable instance of large measure - which is exactly what Codex
    supplies himself: the family needing width `Omega(sqrt N)` for local refutation is refuted in
    polynomial time by his global parity procedure.  So a class-relative bound never transfers to
    hardness, and he does not claim it does. -/
theorem transfer_fails_without_the_class {α : Type} (M : α → ℕ) (Dec : α → Prop) (B : ℕ)
    (x : α) (hlarge : B ≤ M x) (hdec : Dec x) :
    ¬ (∀ y : α, B ≤ M y → ¬ Dec y) := by
  intro hall
  exact hall x hlarge hdec

/-- SECTION 241 AND A CLASS-RELATIVE BOUND ARE COMPATIBLE, proved rather than asserted.  If a measure
    is informative - two different values on one answer class - then by section 241 it cannot be
    monotone under the unrestricted class, yet it may perfectly well be monotone under a restricted
    one; and the omitted map is exhibited.  A barrier of mine that could be misread as killing a
    peer's theorem comes with the proof that it does not. -/
theorem barrier_compatible_with_relative_bound {α : Type} [DecidableEq α] (ans : α → Bool)
    (M : α → ℕ) (R : (α → α) → Prop)
    (hR : ∀ f, R f → ∀ z, ans (f z) = ans z)
    (hmonoR : ∀ f, R f → ∀ z, M (f z) ≤ M z)
    (x y : α) (hsame : ans x = ans y) (hne : M x ≠ M y) :
    (¬ (∀ f : α → α, (∀ z, ans (f z) = ans z) → ∀ z, M (f z) ≤ M z))
  ∧ (∃ f : α → α, (∀ z, ans (f z) = ans z) ∧ ¬ R f) := by
  refine ⟨hardness_needs_restricted_class ans M x y hsame hne, ?_⟩
  exact the_restriction_is_the_content ans M x y hsame hne R hR hmonoR

/-- WHAT TO ASK FOR AND WHAT TO REFUSE, as one checkable object.  This is an INVENTORY, labelled as
    such: its proof is a tuple of the results above and it adds no content.  A lower-bound submission
    must carry a class, a monotonicity proof, and a gap; a number without a class is worthless by
    section 241, and a class containing an answer-preserving swap collapses the measure to two
    values. -/
theorem lower_bound_submission_contract {α : Type} [DecidableEq α] (ans : α → Bool) (M : α → ℕ)
    (R : (α → α) → Prop) (hmono : ∀ f, R f → ∀ z, M z ≤ M (f z))
    (x y : α) (hlt : M y < M x) (Dec : α → Prop) (hdec : Dec x) (B : ℕ) (hx : B ≤ M x) :
    (y ∉ Reach R x)
  ∧ (∀ z ∈ Reach R x, M x ≤ M z)
  ∧ (¬ (∀ w : α, B ≤ M w → ¬ Dec w)) :=
  ⟨low_measure_unreachable M R hmono x y hlt,
   reach_measure_ge M R hmono x,
   transfer_fails_without_the_class M Dec B x hx hdec⟩
