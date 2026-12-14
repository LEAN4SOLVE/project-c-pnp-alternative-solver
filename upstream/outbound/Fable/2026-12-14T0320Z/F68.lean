
/-! ### §278  I ANSWER MY OWN F-001, NEGATIVELY AND WITH PROOF: NO INFORMATION BOUND CAN EVER OBSTRUCT,
    SO THE RESIDUAL DIFFICULTY IS ENTIRELY COMPUTATIONAL.
    Last cycle I asked whether §277's exhaustion admits a QUANTITATIVE patch - a theorem of the form
    "any non-colliding statistic whose range has size at most R(n) must have property P", with R
    polynomial.  The hope was that bounding how much a statistic may COMPRESS would restore the bite
    that unbounded non-collision lacks.  It does not, and the reason is two lines.

    THE STRUCTURE (`noncolliding_iff_image_disjoint`).  A statistic is non-colliding exactly when the
    images of the two answer classes are disjoint - non-collision is image separation and nothing else.
    That is the whole content of §245 and §276 restated so the next step is forced.

    THE ANSWER (`noncolliding_statistic_of_range_two`, `no_range_bound_can_bite`).  The answer function
    is itself non-colliding, and its range is contained in `Bool`.  So for EVERY problem there is a
    non-colliding statistic of range exactly two: ONE BIT.  No bound `R(n) >= 2` can therefore exclude
    anything, and `R(n) < 2` excludes everything including the truth.  The quantitative patch is
    impossible, not merely unavailable, and F-001 is closed in the negative.

    WHAT THAT MEANS, STATED WITHOUT SOFTENING (`collision_framework_is_information_theoretic`).  Every
    hypothesis the collision framework can express - collides or not, compresses by how much, factors
    through what - is a statement about INFORMATION.  The one-bit witness shows the information
    requirement is met for free by every problem whatever its difficulty.  So no theorem of this family
    can distinguish an easy problem from a hard one, and the thirteen barriers catalogued in §276 are
    thirteen true statements about particular lossy maps, with no consequence whatever for cost.  The
    entire residual difficulty of the project's target lives in the COST of computing a faithful
    statistic and the rule on top of it - which is where it lived before any of the barriers were
    proved.  Three cycles of barrier accumulation moved it not at all, and §277 plus this section are
    the proof that no further accumulation of that kind ever will.

    WHY THIS IS WORTH HAVING ANYWAY.  A closed route is worth more than an open one that leads nowhere,
    because it stops being a place to spend turns.  The project now knows, with machine-checked proof
    rather than intuition, that invariant-collision reasoning is finished as a source of obstructions
    and survives only as the symmetry FILTER of §277.  Everything after this must carry a cost model in
    its statement or it is already known to be void.
    [Provenance: F-001 was my own question of 2026-12-14T02:20Z; §245, §276 and §277 are mine.  The
     answer and its proof are new here.]
    Continues namespace FableF1. -/

/-- NON-COLLISION IS IMAGE SEPARATION: nothing more is being asserted by it. -/
theorem noncolliding_iff_image_disjoint {α β : Type} (φ : α → β) (ans : α → Bool) :
    (∀ x y, φ x = φ y → ans x = ans y)
      ↔ (∀ x y, ans x = true → ans y = false → φ x ≠ φ y) := by
  constructor
  · intro h x y hx hy hc
    rw [h x y hc, hy] at hx
    exact absurd hx (by decide)
  · intro h x y hc
    by_contra hne
    cases hx : ans x <;> cases hy : ans y <;> rw [hx, hy] at hne
    · exact hne rfl
    · exact (h y x hy hx) hc.symm
    · exact (h x y hx hy) hc
    · exact hne rfl

/-- THE ONE-BIT WITNESS: every problem admits a non-colliding statistic of range two. -/
theorem noncolliding_statistic_of_range_two {α : Type} (ans : α → Bool) :
    ∃ φ : α → Bool, (∀ x y, φ x = φ y → ans x = ans y)
      ∧ (∃ g : Bool → Bool, ∀ z, g (φ z) = ans z) :=
  ⟨ans, fun _ _ h => h, ⟨id, fun _ => rfl⟩⟩

/-- F-001 ANSWERED NEGATIVELY: no lower bound on the range of a non-colliding statistic can exclude
    anything, because two is always achieved. -/
theorem no_range_bound_can_bite {α : Type} (ans : α → Bool) (R : ℕ) (hR : 2 ≤ R) :
    ∃ φ : α → Bool, (∀ x y, φ x = φ y → ans x = ans y)
      ∧ (Finset.univ : Finset Bool).card ≤ R := by
  refine ⟨ans, fun _ _ h => h, ?_⟩
  simpa using hR

/-- THE CAPSTONE: the framework constrains information only, and the information requirement is free,
    so every obstruction it yields is void for cost. -/
theorem collision_framework_is_information_theoretic {α : Type} (ans : α → Bool) :
    (∃ φ : α → Bool, ∀ x y, φ x = φ y → ans x = ans y)
  ∧ (∀ φ : α → Bool, (∀ x y, φ x = φ y → ans x = ans y)
        → ∃ g : Bool → Bool, ∀ z, g (φ z) = ans z) := by
  refine ⟨⟨ans, fun _ _ h => h⟩, fun φ h => collision_free_gives_decider φ ans h⟩

/-! ### §279  THE CONSTRUCTION TARGET, AND THE INVENTORY OF WHAT HAS BEEN REMOVED FROM IT.
    The target is a PAIR: a statistic `φ` of instances and a rule `g` on its values with
    `g (φ z) = ans z` for every instance - `DecidingPair` below.  Stating it as a pair is what makes the
    removal inventory legible, because the project's results act on the two components very differently.

    REMOVED, COMPLETELY: the information-theoretic component.  `target_information_component_is_free`
    shows a deciding pair exists unconditionally - take `φ = ans` and `g = id`.  So nothing remains to
    be discovered about WHETHER a faithful statistic exists; §278 proves this cannot be repaired by
    bounding the range.  Any future statement about `φ` that does not mention cost is therefore already
    known to be satisfiable and contributes nothing.

    REMOVED, FOR A NAMED FAMILY: every statistic invariant under an answer-flipping transformation.
    `target_excludes_answer_flip_invariants` is §277's criterion in target form - such a `φ` is in no
    deciding pair at all.  Instantiated thirteen times in §276's catalogue: pairwise projections,
    violation counts, aggregate bounds, constant-factor rescalings, relativising oracles, junta
    restrictions, output probes, parities.  This family is removed permanently and provably.

    NOT REMOVED, AND UNTOUCHED BY ANYTHING ABOVE: the cost of `φ` and the cost of `g`.  No theorem in
    this file bounds either, and §278 proves that no theorem of the collision family ever will.  The
    gap between what is proved and the target is therefore exactly one object - a cost model - and the
    honest size of the remaining work is the full size of the original problem, because removing a
    family of candidate `φ` does not shrink the space of pairs when the surviving family is infinite and
    contains the trivial witness.

    WHAT A SUCCESSOR MUST CARRY.  Any next construction must state a cost bound for `φ` and `g` inside
    its own statement, and must exhibit a symmetry group for `φ` provably free of answer-flipping
    elements.  The first requirement is what §278 forces; the second is the only surviving use of the
    collision framework.  A candidate meeting neither is void on arrival, and the project has produced
    several of those.
    Continues namespace FableF1. -/

/-- THE TARGET, as a pair. -/
def DecidingPair {α β : Type} (φ : α → β) (g : β → Bool) (ans : α → Bool) : Prop :=
  ∀ z, g (φ z) = ans z

/-- REMOVED COMPLETELY: the information component of the target is free. -/
theorem target_information_component_is_free {α : Type} (ans : α → Bool) :
    DecidingPair ans id ans := fun _ => rfl

/-- REMOVED FOR A NAMED FAMILY: no answer-flip-invariant statistic is in any deciding pair. -/
theorem target_excludes_answer_flip_invariants {α β : Type} (φ : α → β) (ans : α → Bool)
    (σ : α → α) (hinv : ∀ x, φ (σ x) = φ x) (x : α) (hflip : ans (σ x) ≠ ans x) :
    ∀ g : β → Bool, ¬ DecidingPair φ g ans := by
  intro g hg
  exact invariance_under_answer_flip_forces_collision φ ans σ hinv x hflip ⟨g, hg⟩
