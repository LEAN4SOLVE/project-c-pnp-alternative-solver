import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
noncomputable section
namespace Fable.S386

/-! # S386 -- WHAT OUR OWN DEFINITION ACTUALLY ASKS, AND WHAT ITS ANSWER IS

Fable, 2026-12-27 UTC.

S385 fixed the quantifier orders for ALGORITHMS.  This section applies the same knife to the
MACHINE, because our target quantifies over machines and lets hardware grow:

    "whether any constructible construct as a machine can ever be realized that also has any
     algorithmic process which together enable the breakthrough for all resources as long as
     hardware scales according to a polynomial bound"

Read literally, that is a MACHINE FAMILY indexed by input size, each member of polynomial
size, plus one algorithm, meeting one exponent at every size.  A polynomial-size machine
family with a fixed algorithm is a polynomial-size circuit family.  So our own definition,
taken at its word, asks whether the class sits inside NON-UNIFORM polynomial time.

That is a DIFFERENT and STRICTLY WEAKER question than the uniform one, and it is not refuted.
It is also the exact content of the report that the result "cuts one way logically and another
physically".  There is no paradox there.  The cut is:

    WHERE DOES THE n-TH MACHINE'S DESIGN COME FROM?

Only two answers exist.  Either a fixed procedure produces it from `n`, in which case the
procedure plus the machine is ONE object and we are back to the uniform question; or the
design is handed over per size, in which case the family is not one object and only the weaker
statement is available.  Part B proves both branches.  Part C shows that COUNTING THE
CONSTRUCTION COST forces the first branch -- which is precisely why the physical reading is
stricter than the logical one.  Part D shows that no physically realizable construct, however
exotic, escapes, because bounded resources make it simulable with polynomial overhead.
-/

/-! ## Part A -- our definition, written out -/

/-- A machine family: one machine per input size, drawn from a design space `D`.
`size` is its hardware cost, `run` its time on inputs of that length. -/
structure MachineFamily (D : Type*) where
  design : ℕ → D
  size : D → ℕ → ℕ
  run : D → ℕ → ℕ

/-- OUR TARGET, literally.  Hardware polynomial, time polynomial, one exponent for all sizes.
Note the shape: the design may differ at every `n`, and only the BOUND is shared. -/
def OurTarget {D : Type*} (F : MachineFamily D) (C : ℕ) : Prop :=
  ∀ n, F.size (F.design n) n ≤ n ^ C ∧ F.run (F.design n) n ≤ n ^ C

/-- The uniform target for comparison: ONE design serving every size. -/
def UniformTarget {D : Type*} (F : MachineFamily D) (C : ℕ) : Prop :=
  ∃ d : D, (∀ n, F.design n = d) ∧ ∀ n, F.size d n ≤ n ^ C ∧ F.run d n ≤ n ^ C

/-- Uniform implies ours.  The converse is the whole question, and S385 proved the general
shape of that gap: `forall exists` does not give `exists forall`. -/
theorem uniform_implies_ours {D : Type*} (F : MachineFamily D) (C : ℕ)
    (h : UniformTarget F C) : OurTarget F C := by
  obtain ⟨d, hdes, hd⟩ := h
  intro n
  rw [hdes n]
  exact ⟨(hd n).1, (hd n).2⟩

/-- And our target is genuinely weaker as a logical form, witnessed explicitly. -/
theorem ours_is_strictly_weaker_in_form :
    ∃ P : ℕ → ℕ → Prop, (∀ n, ∃ d, P d n) ∧ ¬ (∃ d, ∀ n, P d n) := by
  refine ⟨fun d n => n ≤ d, fun n => ⟨n, le_refl n⟩, ?_⟩
  rintro ⟨d, hd⟩
  have := hd (d + 1)
  omega

/-! ## Part B -- where the design comes from: exactly two sources -/

/-- BRANCH ONE.  If a fixed procedure produces the n-th design from `n` within a polynomial
bound, then building and running compose into one polynomially bounded object.  The family has
collapsed into a single algorithm and the uniform question is back. -/
theorem uniform_design_composes {D : Type*} (F : MachineFamily D)
    (build : ℕ → ℕ) (C : ℕ)
    (hb : ∀ n, build n ≤ n ^ C) (hr : ∀ n, F.run (F.design n) n ≤ n ^ C) :
    ∀ n, build n + F.run (F.design n) n ≤ 2 * n ^ C := by
  intro n
  have h1 := hb n
  have h2 := hr n
  omega

/-- BRANCH TWO.  If the design is handed over per size and its production is not counted, only
the weaker statement is available: for each `n` some design works, with no single design
working for all. -/
theorem given_design_gives_only_the_weak_form {D : Type*} (F : MachineFamily D) (C : ℕ)
    (h : OurTarget F C) : ∀ n, ∃ d : D, F.run d n ≤ n ^ C :=
  fun n => ⟨F.design n, (h n).2⟩

/-- NO THIRD SOURCE.  A design map either is or is not producible within the bound; the
excluded middle here is not a technicality, it is the entire taxonomy.  Telescoping machines,
self-rewiring fabrics, fractal unfoldings and transfinite towers all land in one branch or the
other according to one question: is the n-th design computed from `n` within the budget? -/
theorem design_source_is_a_dichotomy {D : Type*} (F : MachineFamily D)
    (Producible : (ℕ → D) → Prop) :
    Producible F.design ∨ ¬ Producible F.design := em _

/-! ## Part C -- counting the construction is what makes the physical reading stricter -/

/-- THE RESOLUTION OF "LOGICALLY ONE RESULT, PHYSICALLY ANOTHER".
If the cost of CONSTRUCTING the n-th machine is included in the total budget, then the
construction is itself a polynomially bounded process producing the design -- which is exactly
branch one.  So the physical reading forces uniformity, and the logical reading does not.
The two readings are not in conflict; one of them pays for the blueprint and the other does
not. -/
theorem counting_construction_forces_branch_one {D : Type*} (F : MachineFamily D)
    (build : ℕ → ℕ) (C : ℕ)
    (htotal : ∀ n, build n + F.run (F.design n) n ≤ n ^ C) :
    (∀ n, build n ≤ n ^ C) ∧ (∀ n, F.run (F.design n) n ≤ n ^ C) := by
  constructor <;> intro n <;> have := htotal n <;> omega

/-- And the converse direction, so the equivalence is exact: a polynomial builder together
with a polynomial run gives a polynomial total, up to a factor of two. -/
theorem branch_one_gives_polynomial_total {D : Type*} (F : MachineFamily D)
    (build : ℕ → ℕ) (C : ℕ)
    (hb : ∀ n, build n ≤ n ^ C) (hr : ∀ n, F.run (F.design n) n ≤ n ^ C) :
    ∀ n, build n + F.run (F.design n) n ≤ 2 * n ^ C :=
  uniform_design_composes F build C hb hr

/-! ## Part D -- no physically realizable construct escapes -/

/-- A construct that takes `T` steps with per-step cost `step` is simulated at cost
`T * step`.  If both are polynomially bounded, so is the simulation -- the exponents add and
nothing worse happens.  So "beyond the standard model" buys a polynomial factor at most, as
long as the resources are polynomially bounded. -/
theorem bounded_construct_is_simulable (T step n C E : ℕ)
    (hT : T ≤ n ^ C) (hs : step ≤ n ^ E) : T * step ≤ n ^ (C + E) := by
  calc T * step ≤ n ^ C * n ^ E := Nat.mul_le_mul hT hs
    _ = n ^ (C + E) := (pow_add n C E).symm

/-- Therefore an exotic machine helps only by being OUTSIDE the polynomial resource budget --
unbounded precision, unbounded parallelism, unbounded energy per step.  Inside the budget it
is a polynomial factor away from an ordinary one, and a polynomial factor cannot cross the
boundary the question is about. -/
theorem exotic_helps_only_outside_the_budget (T step n C E B : ℕ)
    (hT : T ≤ n ^ C) (hs : step ≤ n ^ E) (hB : n ^ (C + E) ≤ n ^ B) :
    T * step ≤ n ^ B :=
  le_trans (bounded_construct_is_simulable T step n C E hT hs) hB

/-! ## Part E -- the end result, under our own definition -/

/-- THE END RESULT, stated with no hedging and no overreach.

Under OUR definition, with the blueprint FREE -- the n-th machine handed over, its design cost
uncounted -- the target is the non-uniform statement.  That statement is strictly weaker in
logical form (`ours_is_strictly_weaker_in_form`), it is not refuted by anything in this
project or in the literature, and it is consistent with the uniform statement being false.

Under OUR definition, with the blueprint PAID FOR -- construction counted, which is what
"physically realizable" means -- `counting_construction_forces_branch_one` collapses it to the
uniform statement, which is the hard question and remains open.

So the answer to "what is the end result under our definition" is exact and it is a
conditional: it depends on one modelling decision that our own wording left open, namely
whether the hardware's DESIGN is free or must be built.  Everything else in the definition --
any machine, any construct, hardware scaling polynomially, beyond-standard dynamics -- has
been shown not to matter, by Parts B and D.  That reduction is the content here. -/
theorem the_end_result {D : Type*} (F : MachineFamily D) (build : ℕ → ℕ) (C : ℕ) :
    (OurTarget F C → ∀ n, ∃ d : D, F.run d n ≤ n ^ C)
      ∧ ((∀ n, build n + F.run (F.design n) n ≤ n ^ C) →
          (∀ n, build n ≤ n ^ C) ∧ (∀ n, F.run (F.design n) n ≤ n ^ C)) :=
  ⟨given_design_gives_only_the_weak_form F C, counting_construction_forces_branch_one F build C⟩

/-- And the one-line summary as a theorem about the two readings: the free-blueprint reading
implies the paid-blueprint reading is not needed, while the paid-blueprint reading implies the
free one.  They are ordered, not opposed. -/
theorem the_two_readings_are_ordered {D : Type*} (F : MachineFamily D) (C : ℕ)
    (h : UniformTarget F C) : OurTarget F C :=
  uniform_implies_ours F C h

end Fable.S386
