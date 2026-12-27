import ProjectC.CodexBooleanMacaulayTransfer
import ProjectC.CodexNAEPolynomialDegree
import ProjectC.CodexDeciderEncoding
import Mathlib.Tactic

noncomputable section
open MvPolynomial

/-!
  Native AG(2,3)/STS(9) core.  This is intentionally not a gadget image: it
  records the exact 9-point/12-line incidence list and packages its native
  NAE polynomial generators for the finite Macaulay witness carrier.
-/

structure Triple9 where
  a : Fin 9
  b : Fin 9
  c : Fin 9
  deriving DecidableEq, Fintype

def ag23Clauses : List Triple9 :=
  [ ⟨0,1,2⟩, ⟨3,4,5⟩, ⟨6,7,8⟩,
    ⟨0,3,6⟩, ⟨1,4,7⟩, ⟨2,5,8⟩,
    ⟨0,4,8⟩, ⟨1,5,6⟩, ⟨2,3,7⟩,
    ⟨0,5,7⟩, ⟨1,3,8⟩, ⟨2,4,6⟩ ]

def proper9 (t : Triple9) : Bool :=
  (t.a != t.b) && (t.a != t.c) && (t.b != t.c)

def pairEq9 (a b c d : Fin 9) : Bool :=
  (a == c && b == d) || (a == d && b == c)

def sharePair9 (s t : Triple9) : Bool :=
  pairEq9 s.a s.b t.a t.b || pairEq9 s.a s.b t.a t.c || pairEq9 s.a s.b t.b t.c ||
  pairEq9 s.a s.c t.a t.b || pairEq9 s.a s.c t.a t.c || pairEq9 s.a s.c t.b t.c ||
  pairEq9 s.b s.c t.a t.b || pairEq9 s.b s.c t.a t.c || pairEq9 s.b s.c t.b t.c

def ag23ClauseMap : Fin 12 → Fin 3 → Fin 9
  | 0 => ![0,1,2] | 1 => ![3,4,5] | 2 => ![6,7,8]
  | 3 => ![0,3,6] | 4 => ![1,4,7] | 5 => ![2,5,8]
  | 6 => ![0,4,8] | 7 => ![1,5,6] | 8 => ![2,3,7]
  | 9 => ![0,5,7] | 10 => ![1,3,8] | 11 => ![2,4,6]

def ag23Gens : Fin 12 → MvPolynomial (Fin 9) (ZMod 2) :=
  fun i => naePolynomial (ag23ClauseMap i)

def ag23Satisfies (a : Fin 9 → Bool) : Prop :=
  ∀ i : Fin 12, naeClauseCheck a (ag23ClauseMap i) = true

def ag23SatisfiesBool (a : Fin 9 → Bool) : Bool :=
  (List.ofFn (fun i : Fin 12 => naeClauseCheck a (ag23ClauseMap i))).all id

def ag23AllAssignmentsRejected : Bool :=
  ((Finset.filter (fun a => ag23SatisfiesBool a = true)
      (Finset.univ : Finset (Fin 9 → Bool))).card == 0)

theorem ag23Clauses_proper_linear :
    ag23Clauses.all proper9 = true ∧
    ag23Clauses.all (fun s =>
      ag23Clauses.all (fun t => (s == t) || !(sharePair9 s t))) = true := by
  decide

theorem ag23Clauses_nodup_count :
    ag23Clauses.Nodup ∧ ag23Clauses.length = 12 := by
  decide

theorem ag23_native_generator_degree_le_two :
    ∀ i : Fin 12, (ag23Gens i).totalDegree ≤ 2 := by
  intro i
  exact nae_polynomial_degree_le_two (ag23ClauseMap i)

theorem ag23_native_macaulayWitnessRing_is_directly_defined
    {d : ℕ} {p : MvPolynomial (Fin 9) (ZMod 2)} :
    MacaulayWitnessRing ag23Gens d p ↔
      ∃ terms : List (Fin 12 × MvPolynomial (Fin 9) (ZMod 2)),
        p = (terms.map (fun t => t.2 * ag23Gens t.1)).sum ∧
        ∀ t ∈ terms, t.2.totalDegree + (ag23Gens t.1).totalDegree ≤ d := by
  rfl

/- The native core is not merely a structural object: its unsatisfiability is
   independently checked by finite Boolean computation inside Lean.  This is
   deliberately a finite theorem about this exact 9-point instance, not an
   asymptotic hardness claim. -/
set_option maxRecDepth 100000 in
theorem ag23_all_assignments_rejected : ag23AllAssignmentsRejected = true := by
  decide
