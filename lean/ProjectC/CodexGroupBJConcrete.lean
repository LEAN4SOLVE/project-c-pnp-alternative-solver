import ProjectC.CodexGroupBJ
import Mathlib.Tactic

namespace ProjectC

/-! Exact 22-variable/21-clause incidence list for the corrected symmetric
    `(1,1)` sign gadget.  The semantic projection is `genuine_symmetric_sign_projection`;
    this module separately audits the concrete target-class incidence data. -/

structure Triple22 where
  a : Fin 22
  b : Fin 22
  c : Fin 22
  deriving DecidableEq, Fintype

def bjClauses : List Triple22 :=
  [ ⟨0,3,4⟩, ⟨0,5,6⟩, ⟨1,3,5⟩, ⟨1,4,6⟩, ⟨2,3,6⟩, ⟨2,4,5⟩,
    ⟨7,10,11⟩, ⟨7,12,13⟩, ⟨8,10,12⟩, ⟨8,11,13⟩, ⟨9,10,13⟩, ⟨9,11,12⟩,
    ⟨14,0,1⟩, ⟨15,7,8⟩,
    ⟨2,16,17⟩, ⟨9,18,19⟩, ⟨9,20,21⟩,
    ⟨16,18,20⟩, ⟨16,19,21⟩, ⟨17,18,21⟩, ⟨17,19,20⟩ ]

def proper22 (t : Triple22) : Bool :=
  (t.a != t.b) && (t.a != t.c) && (t.b != t.c)

def pairEq22 (a b c d : Fin 22) : Bool :=
  (a == c && b == d) || (a == d && b == c)

def sharePair22 (s t : Triple22) : Bool :=
  pairEq22 s.a s.b t.a t.b || pairEq22 s.a s.b t.a t.c ||
  pairEq22 s.a s.b t.b t.c || pairEq22 s.a s.c t.a t.b ||
  pairEq22 s.a s.c t.a t.c || pairEq22 s.a s.c t.b t.c ||
  pairEq22 s.b s.c t.a t.b || pairEq22 s.b s.c t.a t.c ||
  pairEq22 s.b s.c t.b t.c

def contains22 (v : Fin 22) (t : Triple22) : Bool :=
  (t.a == v) || (t.b == v) || (t.c == v)

theorem bjClauses_concrete_incidence_audit :
    bjClauses.length = 21 ∧
    bjClauses.Nodup ∧
    bjClauses.all proper22 = true ∧
    bjClauses.all (fun s =>
      bjClauses.all (fun t => (s == t) || !(sharePair22 s t))) = true ∧
    (∀ v : Fin 22, (bjClauses.filter (contains22 v)).length ≤ 4) := by
  decide

end ProjectC
