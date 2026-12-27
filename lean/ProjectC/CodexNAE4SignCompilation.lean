import Mathlib.Tactic

/-!
  Codex NAE-4/sign-gadget closure.

  This file is deliberately semantic: it proves the exact finite projection of
  the eight-variable Fano-split sign gadget and then composes that projection
  with the two-clause signed NAE-4 decomposition.  It does not claim a global
  reduction theorem; properness, linearity, and occurrence accounting for a
  family must still be checked on the concrete incidence data.
-/

namespace ProjectC

structure Triple8 where
  a : Fin 8
  b : Fin 8
  c : Fin 8
  deriving DecidableEq, Fintype

def fanoSplitClauses : List Triple8 :=
  [ ⟨0, 2, 3⟩, ⟨1, 4, 5⟩, ⟨1, 6, 7⟩,
    ⟨2, 4, 6⟩, ⟨2, 5, 7⟩, ⟨3, 4, 7⟩, ⟨3, 5, 6⟩ ]

def tripleProperB (t : Triple8) : Bool :=
  (t.a != t.b) && (t.a != t.c) && (t.b != t.c)

def pairEqB (x₁ x₂ y₁ y₂ : Fin 8) : Bool :=
  (x₁ == y₁ && x₂ == y₂) || (x₁ == y₂ && x₂ == y₁)

def sharePairB (s t : Triple8) : Bool :=
  pairEqB s.a s.b t.a t.b || pairEqB s.a s.b t.a t.c ||
  pairEqB s.a s.b t.b t.c || pairEqB s.a s.c t.a t.b ||
  pairEqB s.a s.c t.a t.c || pairEqB s.a s.c t.b t.c ||
  pairEqB s.b s.c t.a t.b || pairEqB s.b s.c t.a t.c ||
  pairEqB s.b s.c t.b t.c

def tripleContainsB (v : Fin 8) (t : Triple8) : Bool :=
  (t.a == v) || (t.b == v) || (t.c == v)

theorem fanoSplitClauses_proper :
    fanoSplitClauses.all tripleProperB = true := by
  decide

theorem fanoSplitClauses_linear :
    fanoSplitClauses.all (fun s =>
      fanoSplitClauses.all (fun t => (s == t) || !(sharePairB s t))) = true := by
  decide

theorem fanoSplitClauses_occurrence_le_three :
    ∀ v : Fin 8,
      (fanoSplitClauses.filter (tripleContainsB v)).length ≤ 3 := by
  decide

theorem fanoSplitClauses_nodup_and_count :
    fanoSplitClauses.Nodup ∧ fanoSplitClauses.length = 7 := by
  decide

theorem nae4_fano_split_clause_and_auxiliary_counts :
    (2 + 7 = 9) ∧ (2 + 6 = 8) := by
  decide

def nae3 (a b c : Bool) : Prop := ¬ (a = b ∧ b = c)
def nae4 (a b c d : Bool) : Prop := ¬ (a = b ∧ b = c ∧ c = d)

def fanoSplitSat (y z p₁ p₂ p₃ p₄ p₅ p₆ : Bool) : Prop :=
  nae3 y p₁ p₂ ∧
  nae3 z p₃ p₄ ∧
  nae3 z p₅ p₆ ∧
  nae3 p₁ p₃ p₅ ∧
  nae3 p₁ p₄ p₆ ∧
  nae3 p₂ p₃ p₆ ∧
  nae3 p₂ p₄ p₅

/-- The split-Fano gadget has exactly the inequality relation on its two ports.
    This is an exhaustive finite Boolean proof, not a hand-checked claim. -/
theorem fanoSplit_projection (y z : Bool) :
    (∃ p₁ p₂ p₃ p₄ p₅ p₆ : Bool, fanoSplitSat y z p₁ p₂ p₃ p₄ p₅ p₆) ↔ y ≠ z := by
  cases y <;> cases z <;> simp [fanoSplitSat, nae3, Bool.exists_bool]

/-- NAE-4 is complement closed. -/
theorem nae4_complement_closed (a b c d : Bool) :
    nae4 (!a) (!b) (!c) (!d) ↔ nae4 a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [nae4]

/-- The signed two-clause NAE-4 decomposition, stated without any gadget. -/
theorem nae4_signed_auxiliary (a b c d : Bool) :
    (∃ y : Bool, nae3 a b y ∧ nae3 c d (!y)) ↔ nae4 a b c d := by
    cases a <;> cases b <;> cases c <;> cases d <;> simp [nae3, nae4]

/-- Full unsigned compilation: the sign is represented by the split-Fano
    gadget, so only unsigned NAE-3 predicates occur in the witness. -/
theorem nae4_unsigned_fano_split_compilation (a b c d : Bool) :
    (∃ y z p₁ p₂ p₃ p₄ p₅ p₆ : Bool,
      nae3 a b y ∧ nae3 c d z ∧ fanoSplitSat y z p₁ p₂ p₃ p₄ p₅ p₆) ↔
    nae4 a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [fanoSplitSat, nae3, nae4, Bool.exists_bool]

/-- The compilation uses 8 auxiliary variables and 9 NAE-3 clauses per NAE-4
    source clause (two interface clauses plus seven split-Fano clauses). -/
theorem nae4_fano_split_blowup (n₀ k : ℕ) :
    let n := n₀ + 8 * k
    let m := 9 * k
    3 * m ≤ 4 * n := by
  intro n m
  dsimp [n, m]
  omega

end ProjectC
