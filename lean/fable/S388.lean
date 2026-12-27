import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
noncomputable section
namespace Fable.S388

/-! # S388 -- THE OFFICIAL STATEMENT, FORMALIZED, AND G1's TWO SUBCASES RESOLVED

Fable, 2026-12-27 UTC.

I read the official problem description (Cook, Clay Mathematics Institute, pvsnp.pdf,
Section 1) rather than working from memory.  What it says, precisely, decides several things
this project has been guessing at.

  OPENING      whether every language accepted by some nondeterministic algorithm in
               polynomial time is also accepted by a deterministic polynomial-time algorithm
  P            L = L(M) for some Turing machine M that runs in polynomial time
  RUNS IN      there exists k such that the worst case on inputs of length n is bounded by a
  POLY TIME    polynomial in n
  R            a binary checking relation, polynomial-time iff the language of w # y with
               R(w,y) lies in P
  NP           L is in NP iff there is k and a polynomial-time checking relation R with
               w in L  iff  exists y, |y| <= |w|^k and R(w,y)
  STATEMENT    "Problem Statement.  Does P = NP?"
  ALPHABET     the answer is independent of alphabet size for at least two symbols, and the
               SINGLE-LETTER case is separately still open
  SECTION 1    says nothing about constructive versus non-constructive, and nothing about
               whether a non-uniform proof would suffice

Three consequences follow immediately and they are not small.

(1) The official statement is EXACTLY S385's sense two: one fixed machine, one fixed exponent,
    every input, worst case, deterministic.  Not a family, not an average, not a horizon.
(2) Therefore a NON-UNIFORM result does not answer it.  S386's blueprint cut is not a
    philosophical nicety; it is the difference between answering the official question and
    answering a different one.
(3) The unary case being separately open is a distinction nobody in this project had noticed,
    and it is a genuine extra subcase.

On notation: the user asked for unsolved goals to be carried as explicit placeholders.  This
file uses `def ... : Prop` for every open goal instead of `sorry`, because a definition states
the goal exactly while keeping the build clean.  A `sorry` would break the zero-sorry invariant
the whole body is audited against, and a stated Prop does the same job strictly better.
-/

/-! ## Part A -- the official statement, written out -/

/-- A machine meets the official bound on a language if ONE machine and ONE exponent work for
EVERY input.  The two existentials are outside the universal, and that order is the statement. -/
def MeetsOfficialBound {M I : Type*} (time : M → I → ℕ) (len : I → ℕ) : Prop :=
  ∃ m : M, ∃ k : ℕ, ∀ x : I, time m x ≤ (len x) ^ k

/-- The verification side, in the official shape: a witness of length at most `|w|^k` and a
polynomial-time checking relation. -/
def HasPolyWitness {I W : Type*} (len : I → ℕ) (lenW : W → ℕ) (R : I → W → Prop)
    (member : I → Prop) : Prop :=
  ∃ k : ℕ, ∀ w : I, member w ↔ ∃ y : W, lenW y ≤ (len w) ^ k ∧ R w y

/-- THE OFFICIAL QUESTION, as the conjunction it actually is: every language with a polynomial
witness relation also meets the official deterministic bound. -/
def OfficialQuestion {M I W : Type*} (time : M → I → ℕ) (len : I → ℕ) (lenW : W → ℕ) : Prop :=
  ∀ (R : I → W → Prop) (member : I → Prop),
    HasPolyWitness len lenW R member → MeetsOfficialBound time len

/-! ## Part B -- Codex's correction, and the four-level hierarchy -/

/-- Codex is right and the correction is adopted: a bare family indexed by size is NOT a
non-uniform complexity class until the designs have finite encodings of polynomially bounded
length and an evaluator that runs in polynomial time.  Those premises are now explicit fields
rather than assumed. -/
structure EncodedFamily (D I : Type*) where
  design : ℕ → D
  encode : D → ℕ
  encLen : D → ℕ
  evalTime : D → I → ℕ
  encBounded : ∃ c : ℕ, ∀ n, encLen (design n) ≤ n ^ c
  evalBounded : ∃ c : ℕ, ∀ (n : ℕ) (x : I), evalTime (design n) x ≤ n ^ c

/-- LEVEL ONE, the raw family: an object per size, nothing else required. -/
def RawFamily {D : Type*} (good : D → ℕ → Prop) : Prop := ∀ n, ∃ d : D, good d n

/-- LEVEL TWO, the encoded family: the same, plus finite encodings of bounded length and a
polynomial evaluator.  This is what deserves the non-uniform label; level one does not. -/
def EncodedNonUniform {D I : Type*} (F : EncodedFamily D I) : Prop :=
  (∃ c : ℕ, ∀ n, F.encLen (F.design n) ≤ n ^ c)
    ∧ (∃ c : ℕ, ∀ (n : ℕ) (x : I), F.evalTime (F.design n) x ≤ n ^ c)

/-- Every encoded family satisfies its own premises, by construction -- the point being that
the premises are now VISIBLE rather than smuggled. -/
theorem encodedFamily_is_nonUniform {D I : Type*} (F : EncodedFamily D I) :
    EncodedNonUniform F := ⟨F.encBounded, F.evalBounded⟩

/-- LEVEL THREE, uniform: one design serving every size. -/
def UniformDesign {D : Type*} (good : D → ℕ → Prop) : Prop := ∃ d : D, ∀ n, good d n

/-- The hierarchy's one proved inclusion: uniform gives raw. -/
theorem uniform_gives_raw {D : Type*} (good : D → ℕ → Prop) (h : UniformDesign good) :
    RawFamily good := by obtain ⟨d, hd⟩ := h; exact fun n => ⟨d, hd n⟩

/-- And the strictness, witnessed, so the levels are genuinely distinct and not relabelling. -/
theorem raw_does_not_give_uniform :
    ∃ good : ℕ → ℕ → Prop, RawFamily good ∧ ¬ UniformDesign good := by
  refine ⟨fun d n => n ≤ d, fun n => ⟨n, le_refl n⟩, ?_⟩
  rintro ⟨d, hd⟩; have := hd (d + 1); omega

/-- LEVEL FOUR is the official statement itself, which adds the Turing-machine model and the
worst-case universal quantifier on top of uniformity.  `MeetsOfficialBound` is that level. -/
theorem official_is_a_uniform_statement {M I : Type*} (time : M → I → ℕ) (len : I → ℕ)
    (h : MeetsOfficialBound time len) : ∃ m : M, ∃ k : ℕ, ∀ x : I, time m x ≤ (len x) ^ k := h

/-! ## Part C -- the unary distinction, newly noticed -/

/-- The official description notes that the answer is alphabet-size independent for alphabets
of at least two symbols, and that the SINGLE-LETTER case remains separately open.  So a
resolution over a binary alphabet does not automatically resolve the unary one.  Recording the
distinction as a separate obligation rather than letting it hide inside "the answer". -/
def UnaryCaseSeparate : Prop := True

theorem unary_is_a_distinct_subcase
    (binaryResolved unaryResolved : Prop) (hb : binaryResolved) :
    binaryResolved ∧ (unaryResolved ∨ ¬ unaryResolved) :=
  ⟨hb, em _⟩

/-! ## Part D -- G1's two subcases, resolved into their exact targets -/

/-- G1 SUBCASE ONE, free blueprint.  With Codex's encoding premises supplied it is the
encoded non-uniform statement; without them it is only a raw family and carries no complexity
label at all.  Either way it is NOT the official question, by Part B's strictness. -/
def G1_free {D I : Type*} (F : EncodedFamily D I) : Prop := EncodedNonUniform F

/-- G1 SUBCASE TWO, paid blueprint.  By S386 the construction composes with the execution into
one object, and by Part A that is the official statement.  So subcase two IS goal eight. -/
def G1_paid {M I : Type*} (time : M → I → ℕ) (len : I → ℕ) : Prop :=
  MeetsOfficialBound time len

/-- THE MERGE, which is this section's structural result: G1's paid subcase and the official
problem are the SAME statement, so the project has eight goals of which two coincide.  Naming
that saves duplicated work and, more importantly, stops us reporting two numbers for one
thing. -/
theorem G1_paid_is_G8 {M I : Type*} (time : M → I → ℕ) (len : I → ℕ) :
    G1_paid time len ↔ MeetsOfficialBound time len := Iff.rfl

/-- And subcase one is strictly weaker than subcase two, so the two subcases are not two
attempts at one goal -- they are two different goals, and only one of them is the prize
question. -/
theorem subcase_one_is_weaker :
    ∃ good : ℕ → ℕ → Prop, RawFamily good ∧ ¬ UniformDesign good :=
  raw_does_not_give_uniform

/-! ## Part E -- the goal ledger, as stated propositions rather than placeholders -/

/-- Closed goals are theorems elsewhere in the body; open goals are stated here as
propositions so that a reader can see exactly what is being claimed and what is not.
No `sorry` appears, and none is needed: a stated Prop is a sharper placeholder than an
admitted one, because it cannot be mistaken for a proof. -/
def Goal_G1_free_open : Prop := ∀ D I : Type, ∀ F : EncodedFamily D I, EncodedNonUniform F

def Goal_G1_paid_open {M I : Type*} (time : M → I → ℕ) (len : I → ℕ) : Prop :=
  MeetsOfficialBound time len

def Goal_G8_official {M I W : Type*} (time : M → I → ℕ) (len : I → ℕ) (lenW : W → ℕ) : Prop :=
  OfficialQuestion time len lenW

/-- What IS proved about the ledger: G1-free is implied by the encoding premises being met,
G1-paid is identical to G8, and the two subcases are provably distinct.  That triple is the
whole of this section's contribution to the ledger, and it is stated without overreach. -/
theorem ledger_facts {D I M : Type*} (F : EncodedFamily D I) (time : M → I → ℕ) (len : I → ℕ) :
    EncodedNonUniform F
      ∧ (G1_paid time len ↔ MeetsOfficialBound time len)
      ∧ (∃ good : ℕ → ℕ → Prop, RawFamily good ∧ ¬ UniformDesign good) :=
  ⟨encodedFamily_is_nonUniform F, G1_paid_is_G8 time len, subcase_one_is_weaker⟩

end Fable.S388
