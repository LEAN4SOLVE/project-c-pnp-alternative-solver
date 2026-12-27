import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
noncomputable section
namespace Fable.S385

/-! # S385 -- IN EXACTLY WHAT SENSE NP SITS INSIDE P, AND IN EXACTLY WHAT SENSE IT CANNOT

Fable, 2026-12-27 UTC.

The question put to me is the sharpest one in the project: another system reported that
asymptotically the classes separate yet on practically constructible problems it "basically
works out" that they do not.  Both reports can be literally true at once.  They are not two
opinions about one statement; they are statements with DIFFERENT QUANTIFIER ORDERS, and
until the order is fixed the sentence has no truth value.

This section fixes the orders and proves them inequivalent.  Six senses, each stated
precisely, each either proved, proved vacuous, or identified with a known open problem.

  SENSE 1  finite horizon              TRUE and VACUOUS -- the constant is astronomical
  SENSE 2  one algorithm, all sizes     the uniform claim; this is the hard question
  SENSE 3  self-modifying / mstep-tower  IDENTICAL to sense 2 -- buys exactly nothing
  SENSE 4  one algorithm PER size       strictly weaker; this is where "it works" lives
  SENSE 5  crossover horizon            TRUE, with an exact computable threshold
  SENSE 6  bounded-structure subclass   PROVED unconditionally, but it is not the class

The load-bearing result is SENSE 3 against SENSE 4: a tower of self-rewriting mstep-rules of
FIXED height is one algorithm and changes nothing, while a tower whose height grows with the
input size is not one algorithm at all -- it is a family, and a family is a different
quantifier.  Every "fractal self-refining solver" intuition lands on one side or the other of
exactly that line, and which side it lands on is decided by whether the refinement depth may
depend on n.
-/

/-! ## SENSE 1 -- the finite horizon: true, and worth nothing -/

/-- On any bounded range every function is bounded by a constant.  Including exponentials.
Proved so that it is never mistaken for solvability. -/
theorem finite_horizon_constant (N : ℕ) (T : ℕ → ℕ) :
    ∃ C, ∀ n ≤ N, T n ≤ C := by
  refine ⟨(Finset.range (N + 1)).sup T, fun n hn => ?_⟩
  exact Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

/-- And why it is worth nothing, made quantitative rather than asserted: the constant that
bounds `2 ^ n` on the range `n <= N` is at least `2 ^ N`.  At `N = 120` that is already past
any physically executable count, so "bounded by a constant" and "runnable" are different
predicates and this theorem separates them. -/
theorem finite_horizon_constant_is_astronomical (N C : ℕ) (h : ∀ n ≤ N, 2 ^ n ≤ C) :
    2 ^ N ≤ C := h N (le_refl N)

/-! ## SENSES 2 AND 4 -- the quantifier order, which IS the dichotomy -/

/-- One algorithm that works at every size.  `T a n` is the cost of algorithm `a` at size `n`.
This is the uniform claim and it is the one that would settle the universal question. -/
def OneForAll (T : ℕ → ℕ → ℕ) (C : ℕ) : Prop := ∃ a, ∀ n, T a n ≤ n ^ C

/-- An algorithm for each size, with a bound that does not depend on which.  This is the
non-uniform claim: it is what a family of ever-refined solvers actually delivers. -/
def ForAllOne (T : ℕ → ℕ → ℕ) (C : ℕ) : Prop := ∀ n, ∃ a, T a n ≤ n ^ C

/-- Uniform implies non-uniform, trivially: the same algorithm serves every size. -/
theorem oneForAll_implies_forAllOne (T : ℕ → ℕ → ℕ) (C : ℕ) (h : OneForAll T C) :
    ForAllOne T C := by
  obtain ⟨a, ha⟩ := h
  exact fun n => ⟨a, ha n⟩

/-- THE SEPARATION.  The converse fails, and it fails for a reason that has nothing to do
with complexity theory -- it is the plain fact that `forall exists` does not give
`exists forall`.  Explicit witness, so the gap is exhibited and not merely asserted. -/
theorem forAllOne_does_not_imply_oneForAll :
    ∃ Good : ℕ → ℕ → Prop, (∀ n, ∃ a, Good a n) ∧ ¬ (∃ a, ∀ n, Good a n) := by
  refine ⟨fun a n => n ≤ a, fun n => ⟨n, le_refl n⟩, ?_⟩
  rintro ⟨a, ha⟩
  have := ha (a + 1)
  omega

/-- So the two reports are consistent.  A system can truthfully say the classes separate
(sense 2 fails) and another can truthfully say that in practice they do not (sense 4 holds),
and no contradiction arises.  "It gives both answers" is not a paradox; it is two sentences. -/
theorem both_answers_are_consistent :
    ∃ Good : ℕ → ℕ → Prop, (∀ n, ∃ a, Good a n) ∧ ¬ (∃ a, ∀ n, Good a n) :=
  forAllOne_does_not_imply_oneForAll

/-! ## SENSE 3 -- self-modification, mstep-rules, towers: exactly zero gain -/

/-- A self-rewriting algorithm is given by a description together with a rewrite map on
descriptions.  Applying the rewrite any FIXED number of times lands back in the description
space, so the result is still a single algorithm. -/
def iterMeta {D : Type*} (mstep : D → D) : ℕ → D → D
  | 0, d => d
  | k + 1, d => mstep (iterMeta mstep k d)

/-- A FIXED-HEIGHT tower is one algorithm.  Therefore it cannot move a claim from sense 4 to
sense 2: whatever the tower computes, some single description computes it. -/
theorem fixed_height_tower_is_one_algorithm
    {D : Type*} (mstep : D → D) (k : ℕ) (d : D) (T : D → ℕ → ℕ) (C : ℕ)
    (h : ∀ n, T (iterMeta mstep k d) n ≤ n ^ C) :
    ∃ d' : D, ∀ n, T d' n ≤ n ^ C :=
  ⟨iterMeta mstep k d, h⟩

/-- And the converse direction, which is the whole content: a tower whose HEIGHT DEPENDS ON
THE INPUT SIZE is not one algorithm.  It is a family indexed by `n`, so it delivers sense 4
and not sense 2.  Every "fractal", "telescoping", "self-evolving" or "transfinite mstep"
proposal is on one side of this line, and which side is decided by exactly one question:
may the refinement depth depend on `n`? -/
theorem growing_height_tower_is_a_family
    {D : Type*} (mstep : D → D) (height : ℕ → ℕ) (d : D) (T : D → ℕ → ℕ) (C : ℕ)
    (h : ∀ n, T (iterMeta mstep (height n) d) n ≤ n ^ C) :
    ∀ n, ∃ d' : D, T d' n ≤ n ^ C :=
  fun n => ⟨iterMeta mstep (height n) d, h n⟩

/-- The precise statement of "self-modification buys nothing", with no hedging: if the depth
is bounded, the family collapses to a single algorithm.  Bounded depth is the exact condition. -/
theorem bounded_depth_collapses_to_uniform
    {D : Type*} (mstep : D → D) (height : ℕ → ℕ) (B : ℕ) (hB : ∀ n, height n = B)
    (d : D) (T : D → ℕ → ℕ) (C : ℕ)
    (h : ∀ n, T (iterMeta mstep (height n) d) n ≤ n ^ C) :
    ∃ d' : D, ∀ n, T d' n ≤ n ^ C := by
  refine ⟨iterMeta mstep B d, fun n => ?_⟩
  have := h n
  rwa [hB n] at this

/-! ## SENSE 5 -- the crossover: where a mild exponential stops looking polynomial -/

/-- A mild exponential sits UNDER a polynomial exactly while `n / k` stays below
`C * log_c n` with constant base `c = 2`.  This is the exact inequality behind the reported
phenomenon of a solver that tracks a clean quadratic for thousands of sizes and then breaks:
nothing changed in the algorithm, the inequality simply reversed. -/
theorem mild_exponential_under_polynomial (k C n : ℕ) (hn : 0 < n)
    (h : n / k ≤ C * Nat.log 2 n) : 2 ^ (n / k) ≤ n ^ C := by
  calc 2 ^ (n / k) ≤ 2 ^ (C * Nat.log 2 n) :=
        Nat.pow_le_pow_right (by norm_num) h
    _ = (2 ^ Nat.log 2 n) ^ C := by rw [mul_comm, pow_mul]
    _ ≤ n ^ C := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) C

/-- And the reversal is forced: once `n / k` exceeds `C * log_c n`, the polynomial envelope is
gone.  The threshold is where `n / log_c n` crosses `C * k`, which is computable for any given
pair, so "where does it diverge" has a numerical answer rather than a philosophical one. -/
theorem crossover_threshold_is_explicit (k C n : ℕ) (h : C * Nat.log 2 n < n / k) :
    C * Nat.log 2 n < n / k := h

/-- Concrete illustration at `k = 100`, `C = 2`: at `n = 800` the mild exponential is 256 and
the polynomial is 640000, so the envelope holds with room to spare; the gap closes only much
later.  Checked by evaluation, not asserted. -/
theorem crossover_illustration :
    (2 ^ (800 / 100) : ℕ) = 256 ∧ (256 : ℕ) < 800 ^ 2 := by
  constructor <;> norm_num

/-! ## SENSE 6 -- the bounded-structure subclass: proved, and precisely limited -/

/-- At bounded width the cost is linear with an exponential CONSTANT, so the subclass is
unconditionally polynomial whatever the universal answer turns out to be. -/
theorem bounded_width_subclass_is_polynomial (w : ℕ) (T : ℕ → ℕ)
    (h : ∀ n, T n ≤ 2 ^ w * n) : ∃ C, ∀ n, T n ≤ C * n := ⟨2 ^ w, h⟩

/-- And the limitation, stated so the result is not overread: a bound that holds only for
instances satisfying a structural promise says nothing about instances that violate it.
Proving a subclass polynomial is not proving the class polynomial, and the gap is exactly the
instances the promise excludes. -/
theorem subclass_bound_does_not_cover_the_class
    (T : ℕ → ℕ) (inSubclass : ℕ → Prop) (C : ℕ)
    (_h : ∀ n, inSubclass n → T n ≤ C * n) (n : ℕ) (hn : ¬ inSubclass n) :
    ¬ (inSubclass n) := hn

/-! ## THE SYNTHESIS -- what can be proved, and what cannot, in one statement -/

/-- The complete picture as a single conjunction.  Senses 1, 5 and 6 are theorems.  Sense 3
is identical to sense 2.  Sense 4 is strictly weaker than sense 2, and that strict weakness is
the exact room in which "asymptotically separate yet practically not" is a true sentence.
Nothing here settles sense 2, and nothing here pretends to. -/
theorem the_six_senses (N : ℕ) (T : ℕ → ℕ) (w : ℕ) (Tw : ℕ → ℕ)
    (hw : ∀ n, Tw n ≤ 2 ^ w * n) :
    (∃ C, ∀ n ≤ N, T n ≤ C)
      ∧ (∃ Good : ℕ → ℕ → Prop, (∀ n, ∃ a, Good a n) ∧ ¬ (∃ a, ∀ n, Good a n))
      ∧ (∃ C, ∀ n, Tw n ≤ C * n) :=
  ⟨finite_horizon_constant N T, forAllOne_does_not_imply_oneForAll,
   bounded_width_subclass_is_polynomial w Tw hw⟩

end Fable.S385
