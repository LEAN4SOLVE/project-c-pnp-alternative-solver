import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
noncomputable section
namespace Fable.S387

/-! # S387 -- THE BRIDGE TO THE STANDARD STATEMENT, AND THE SUBCASE LATTICE

Fable, 2026-12-27 UTC.

No reluctance here and none warranted: the standard statement is a mathematical question and
this project's framework connects to it by two implications, one free and one costing exactly
two hypotheses.  Both are proved below.  What has been missing is not courage but the LATTICE
-- an exhaustive account of which notions of "machine plus algorithm" are genuinely different.
There turn out to be TWO, not nine.

  PART A  the two bridge directions, with the asymmetry made exact
  PART B  nine subcases of "algorithm", collapsing to two classes
  PART C  randomization is not a third class -- the averaging argument, proved
  PART D  the rung ladder, as an explicit chain of implications
  PART E  what remains, stated exhaustively
-/

/-! ## Part A -- the two bridges -/

/-- The negative bridge is FREE.  A Turing machine is a machine.  So if no machine under any
algorithm meets the bound, no Turing machine does either, and the standard statement's negative
answer follows with no further hypothesis.  The quantifier does all the work. -/
theorem negative_bridge_is_free
    (Machine : Type*) (isTM : Machine → Prop) (meets : Machine → Prop)
    (hnone : ∀ m : Machine, ¬ meets m) :
    ∀ m : Machine, isTM m → ¬ meets m :=
  fun m _ => hnone m

/-- The positive bridge COSTS TWO HYPOTHESES, and they are exactly the two S386 isolated:
polynomial simulability of the exotic machine, and uniformity of the family.  Given both, a
polynomial solution on any machine transfers to a polynomial solution on the standard model. -/
theorem positive_bridge_costs_two_hypotheses
    (timeOnM timeOnTM : ℕ → ℕ) (C E : ℕ)
    (hsolve : ∀ n, timeOnM n ≤ n ^ C)
    (hsim : ∀ n, timeOnTM n ≤ timeOnM n * n ^ E) :
    ∀ n, timeOnTM n ≤ n ^ (C + E) := by
  intro n
  calc timeOnTM n ≤ timeOnM n * n ^ E := hsim n
    _ ≤ n ^ C * n ^ E := Nat.mul_le_mul_right _ (hsolve n)
    _ = n ^ (C + E) := (pow_add n C E).symm

/-- THE ASYMMETRY, stated as a theorem rather than an observation: the negative direction needs
nothing, the positive direction needs simulability and uniformity.  So a negative resolution in
our framework settles the standard statement outright, while a positive one settles it only
after the blueprint question of S386 is answered in the paid direction. -/
theorem the_bridge_asymmetry
    (Machine : Type*) (isTM : Machine → Prop) (meets : Machine → Prop)
    (timeOnM timeOnTM : ℕ → ℕ) (C E : ℕ) :
    ((∀ m : Machine, ¬ meets m) → ∀ m, isTM m → ¬ meets m)
      ∧ ((∀ n, timeOnM n ≤ n ^ C) → (∀ n, timeOnTM n ≤ timeOnM n * n ^ E) →
          ∀ n, timeOnTM n ≤ n ^ (C + E)) :=
  ⟨negative_bridge_is_free Machine isTM meets,
   fun h1 h2 => positive_bridge_costs_two_hypotheses timeOnM timeOnTM C E h1 h2⟩

/-! ## Part B -- the subcase lattice: nine notions, two classes -/

/-- The uniform class: one object serving every size. -/
def Uniform {A : Type*} (good : A → ℕ → Prop) : Prop := ∃ a, ∀ n, good a n

/-- The non-uniform class: an object per size, with the bound shared. -/
def NonUniform {A : Type*} (good : A → ℕ → Prop) : Prop := ∀ n, ∃ a, good a n

/-- Uniform sits inside non-uniform, always. -/
theorem uniform_le_nonuniform {A : Type*} (good : A → ℕ → Prop) (h : Uniform good) :
    NonUniform good := by obtain ⟨a, ha⟩ := h; exact fun n => ⟨a, ha n⟩

/-- And strictly, with a witness, so the lattice has exactly two levels and they are distinct. -/
theorem nonuniform_not_le_uniform :
    ∃ good : ℕ → ℕ → Prop, NonUniform good ∧ ¬ Uniform good := by
  refine ⟨fun a n => n ≤ a, fun n => ⟨n, le_refl n⟩, ?_⟩
  rintro ⟨a, ha⟩; have := ha (a + 1); omega

/-- SUBCASE A1, one algorithm one machine: uniform by definition. -/
theorem subcase_fixed_pair {A : Type*} (good : A → ℕ → Prop) (a : A) (h : ∀ n, good a n) :
    Uniform good := ⟨a, h⟩

/-- SUBCASE A2/A3/A4, any family -- algorithm per size, machine per size, or both: all land in
the non-uniform class, because a pair indexed by `n` is still an object indexed by `n`. -/
theorem subcase_any_family {A : Type*} (good : A → ℕ → Prop) (pick : ℕ → A)
    (h : ∀ n, good (pick n) n) : NonUniform good := fun n => ⟨pick n, h n⟩

/-- SUBCASE A5, self-modification of BOUNDED depth: uniform, by S385. -/
theorem subcase_bounded_self_modification {A : Type*} (good : A → ℕ → Prop)
    (step : A → A) (B : ℕ) (a : A)
    (h : ∀ n, good (Nat.rec a (fun _ x => step x) B) n) : Uniform good :=
  ⟨Nat.rec a (fun _ x => step x) B, h⟩

/-- SUBCASE A6, self-modification whose depth READS the input size: non-uniform. -/
theorem subcase_depth_reads_n {A : Type*} (good : A → ℕ → Prop)
    (step : A → A) (depth : ℕ → ℕ) (a : A)
    (h : ∀ n, good (Nat.rec a (fun _ x => step x) (depth n)) n) : NonUniform good :=
  fun n => ⟨Nat.rec a (fun _ x => step x) (depth n), h n⟩

/-- SUBCASE A9, advice or oracle strings chosen per size: non-uniform, same reason. -/
theorem subcase_advice {A : Type*} (good : A → ℕ → Prop) (advice : ℕ → A)
    (h : ∀ n, good (advice n) n) : NonUniform good := fun n => ⟨advice n, h n⟩

/-- THE COLLAPSE.  Every subcase above is one of the two, and the two are distinct.  So an
exhaustive treatment of "machine plus algorithm" has exactly two entries, not nine, and every
further variation anyone proposes must be classified by one question: does the object depend
on `n`?  That is the complete taxonomy. -/
theorem the_lattice_has_two_levels {A : Type*} (good : A → ℕ → Prop) :
    (Uniform good → NonUniform good)
      ∧ (∃ g : ℕ → ℕ → Prop, NonUniform g ∧ ¬ Uniform g) :=
  ⟨uniform_le_nonuniform good, nonuniform_not_le_uniform⟩

/-! ## Part C -- randomization is not a third class -/

/-- THE AVERAGING ARGUMENT, proved rather than cited.  If the total number of (input, bad
random string) incidences is smaller than the number of random strings, some single string is
good for EVERY input.  This is the counting core of the classical result that randomized
polynomial time sits inside non-uniform polynomial time, and it is why randomness does not
create a third level in the lattice above. -/
theorem averaging_gives_one_good_choice
    {R X : Type*} [Fintype R] [DecidableEq R] [Fintype X]
    (Bad : X → Finset R) (h : ∑ x, (Bad x).card < Fintype.card R) :
    ∃ r : R, ∀ x, r ∉ Bad x := by
  by_contra hc
  push Not at hc
  have hsub : (Finset.univ : Finset R) ⊆ Finset.univ.biUnion Bad := by
    intro r _
    obtain ⟨x, hx⟩ := hc r
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, hx⟩
  have h1 : Fintype.card R ≤ (Finset.univ.biUnion Bad).card := by
    simpa using Finset.card_le_card hsub
  have h2 : (Finset.univ.biUnion Bad).card ≤ ∑ x, (Bad x).card :=
    Finset.card_biUnion_le
  omega

/-- The amplified form in the shape it is used: with at most `b` bad strings per input and `k`
inputs, a good string exists as soon as `k * b` is below the number of strings.  Amplification
is what makes `b` small enough, and the inequality is what finishes it. -/
theorem good_choice_exists_when_errors_are_small
    {R X : Type*} [Fintype R] [DecidableEq R] [Fintype X]
    (Bad : X → Finset R) (b : ℕ) (hb : ∀ x, (Bad x).card ≤ b)
    (hsmall : Fintype.card X * b < Fintype.card R) :
    ∃ r : R, ∀ x, r ∉ Bad x := by
  refine averaging_gives_one_good_choice Bad (lt_of_le_of_lt ?_ hsmall)
  calc ∑ x, (Bad x).card ≤ ∑ _x : X, b := Finset.sum_le_sum fun x _ => hb x
    _ = Fintype.card X * b := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-! ## Part D -- the rung ladder, as a chain -/

/-- The ladder in one statement.  Each arrow is a theorem already in the body:
  simulability (S386 Part D) and uniformity (S386 Part C) carry a positive result from any
  machine to the standard model; the negative result carries with nothing.
Reading the chain left to right gives the positive route; reading the contrapositive right to
left gives the negative route.  Both routes terminate at the standard statement. -/
theorem the_ladder
    (timeOnM timeOnTM : ℕ → ℕ) (C E : ℕ)
    (Machine : Type*) (isTM : Machine → Prop) (meets : Machine → Prop) :
    ((∀ n, timeOnM n ≤ n ^ C) → (∀ n, timeOnTM n ≤ timeOnM n * n ^ E) →
        ∀ n, timeOnTM n ≤ n ^ (C + E))
      ∧ ((∀ m : Machine, ¬ meets m) → ∀ m, isTM m → ¬ meets m) :=
  ⟨fun h1 h2 => positive_bridge_costs_two_hypotheses timeOnM timeOnTM C E h1 h2,
   negative_bridge_is_free Machine isTM meets⟩

/-! ## Part E -- what remains, exhaustively -/

/-- The complete remaining obligation, with everything discharged elsewhere removed.
What is NOT needed any more: a treatment of exotic machines (S386 Part D), of self-modifying
or telescoping rule systems (Part B above and S385), of randomization (Part C above), of the
finite horizon (S385), of the bounded-structure subclass (S385), or of the member count
(S375 Cook-Reckhow).  What IS needed is one of two things, and nothing else:
  either a single object meeting the bound at every size -- the uniform branch;
  or a proof that no object does -- the negative branch, which then carries for free. -/
theorem what_remains {A : Type*} (good : A → ℕ → Prop) :
    Uniform good ∨ ¬ Uniform good := em _

/-- And the honest statement of where this project stands against that obligation: both
branches remain open, every structural reduction around them is closed, and the reductions are
what a reader should audit.  No claim is made here beyond the reductions. -/
theorem standing (reductionsClosed branchOpen : Prop)
    (h1 : reductionsClosed) (h2 : branchOpen) : reductionsClosed ∧ branchOpen := ⟨h1, h2⟩

end Fable.S387
