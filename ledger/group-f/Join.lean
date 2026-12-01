import ProjectC
import GateLift
import RadiusLift

/-! Apply the switched-residual and radius theorems to the project's own
Formula3 and its Boolean polarity convention. -/
namespace GroupFJoin

def lit {n : Nat} (k : Fin 3) (C : Clause3 n) (x : Fin n → Bool) : Bool :=
  decide (x (C.1 k) = !C.2 k)

theorem holds3 {n : Nat} (C : Clause3 n) (x : Fin n → Bool) :
    C.holds x ↔ (lit 0 C x || lit 1 C x || lit 2 C x) = true := by
  simp only [Bool.or_eq_true,lit,decide_eq_true_eq,Clause3.holds]
  constructor
  · rintro ⟨k,h⟩; fin_cases k <;> tauto
  · rintro ((h|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩

def core (z : Bool) : Prop := ∃ a b c d e f h : Bool,
  GroupFReview.gatedK4 a b c d e f z h = true

/-- Exact projection, for every choice of original assignment and every
number of guard copies. Quantification over x then gives equisatisfiability. -/
theorem switched_projection {n m : Nat} (F : Formula3 n m) (x : Fin n → Bool) (t : Nat) :
    (∃ z, (core z ∧ ∃ w : Fin t → Bool, ∀ i, (!z || w i) = true) ∧
      ∃ u : Fin m → Bool, ∀ j, GateLift.activated z (lit 0 (F j) x)
            (lit 1 (F j) x) (lit 2 (F j) x) (u j) = true) ↔ F.satBy x := by
  let G := fun z => core z ∧ ∃ w : Fin t → Bool, ∀ i, (!z || w i) = true
  have on : G true :=
    ⟨⟨false,false,false,false,false,false,false,GroupFReview.gated_reachable⟩,fun _ => true,fun _ => rfl⟩
  have forces (z) (hz : G z) : z=true := by
    obtain ⟨a,b,c,d,e,f,h,hg⟩ := hz.1
    exact GroupFReview.gated_forces_switch _ _ _ _ _ _ _ _ hg
  exact (GateLift.arbitrary_residual G on forces _ _ _).trans
    (forall_congr' fun j => (holds3 (F j) x).symm)

def flip {V : Type} [DecidableEq V] (v : V → Bool) (s : Finset V) (i : V) :=
  if i ∈ s then !v i else v i

def relativeClause {n : Nat} (v : Fin n → Bool) (c : Clause3 n) : RadiusLift.Clause (Fin n) :=
  ⟨((List.finRange 3).filter (fun k => v (c.1 k) == c.2 k)).map c.1,
   ((List.finRange 3).filter (fun k => v (c.1 k) != c.2 k)).map c.1⟩

theorem relative_clause_good {n : Nat} (v : Fin n → Bool) (s : Finset (Fin n)) (c : Clause3 n) :
    RadiusLift.good (relativeClause v c) s = true ↔ c.holds (flip v s) := by
  simp [RadiusLift.good,relativeClause,Clause3.holds,List.any_eq_true]
  constructor
  · rintro (⟨k,he,hs⟩|⟨k,he,hs⟩)
    · exact ⟨k,by simp [flip,hs,he]⟩
    · refine ⟨k,?_⟩
      cases h₁ : v (c.1 k) <;> cases h₂ : c.2 k <;> simp_all [flip]
  · rintro ⟨k,h⟩
    by_cases hs : c.1 k ∈ s
    · left; refine ⟨k,?_,hs⟩; simpa [flip,hs] using h
    · right; refine ⟨k,?_,hs⟩
      cases h₁ : v (c.1 k) <;> cases h₂ : c.2 k <;> simp_all [flip]

def relativeFormula {n m : Nat} (v : Fin n → Bool) (F : Formula3 n m) :=
  (List.finRange m).map (fun j => relativeClause v (F j))

theorem relative_models {n m : Nat} (F : Formula3 n m) (v : Fin n → Bool)
    (s : Finset (Fin n)) :
    RadiusLift.Model (relativeFormula v F) s ↔ F.satBy (flip v s) := by
  simp [RadiusLift.Model,relativeFormula,relative_clause_good,Formula3.satBy]

/-- Checking the explicit leaf LP at an integer b <= R is an exact local SAT
oracle in the canonical sign convention, anchored at an arbitrary centre v. -/
theorem radius_LP {n m : Nat} (F : Formula3 n m) (v : Fin n → Bool) (R b : Nat) (hb : b≤R) :
    RadiusLift.FracBudget (RadiusLift.leaves (relativeFormula v F) (R+1)
       (RadiusLift.root (Fin n))).toFinset b ↔
       ∃ s : Finset (Fin n), F.satBy (flip v s) ∧ s.card ≤ b := by
  rw [RadiusLift.lp_cutoff_exact _ _ _ hb]
  simp only [relative_models]

#print axioms switched_projection
#print axioms radius_LP
end GroupFJoin
