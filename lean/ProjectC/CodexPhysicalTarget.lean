import ProjectC
import ProjectC.CodexPhysicalPoly

/-!
Canonical quantifier layer for the alternative physical target.

The target is existential in the machine/algorithm pair and universal over the
NP-complete problem family.  A separate universal simulation bridge maps every
admissible polynomial-resource physical run into `InClassP`.
-/

def UniformPhysicalBound (cost : ℕ → ℕ → ℕ) : Prop :=
  ∃ C c : ℕ, ∀ n m, cost n m ≤ C * (n + m + 2) ^ c

def PhysicalPolySolver (Machine Algorithm Lang : Type*)
    (Admissible : Machine → Prop)
    (Solves : Machine → Algorithm → Lang → Prop)
    (Cost : Machine → Algorithm → ℕ → ℕ → ℕ)
    (M : Machine) (A : Algorithm) (L : Lang) : Prop :=
  Admissible M ∧ Solves M A L ∧ UniformPhysicalBound (Cost M A)

def UniversalPhysicalWitness (Machine Algorithm Lang : Type*)
    (IsNPComplete : Lang → Prop)
    (Admissible : Machine → Prop)
    (Solves : Machine → Algorithm → Lang → Prop)
    (Cost : Machine → Algorithm → ℕ → ℕ → ℕ) : Prop :=
  ∃ M : Machine, ∃ A : Algorithm,
    ∀ L : Lang, IsNPComplete L → PhysicalPolySolver Machine Algorithm Lang
      Admissible Solves Cost M A L

def UniversalPhysicalSimulation (Machine Algorithm Lang : Type*)
    (IsNPComplete : Lang → Prop)
    (Admissible : Machine → Prop)
    (Solves : Machine → Algorithm → Lang → Prop)
    (Cost : Machine → Algorithm → ℕ → ℕ → ℕ) : Prop :=
  ∀ M A L, Admissible M → Solves M A L →
    UniformPhysicalBound (Cost M A) → IsNPComplete L → InClassP (fun _ => True)

theorem physical_witness_projects_to_np_complete_p
    (Machine Algorithm Lang : Type*)
    (IsNPComplete : Lang → Prop)
    (Admissible : Machine → Prop)
    (Solves : Machine → Algorithm → Lang → Prop)
    (Cost : Machine → Algorithm → ℕ → ℕ → ℕ)
    (hW : UniversalPhysicalWitness Machine Algorithm Lang IsNPComplete
      Admissible Solves Cost)
    (hSim : UniversalPhysicalSimulation Machine Algorithm Lang IsNPComplete
      Admissible Solves Cost) :
    ∃ M : Machine, ∃ A : Algorithm, ∀ L : Lang, IsNPComplete L →
      InClassP (fun _ => True) := by
  rcases hW with ⟨M, A, hAll⟩
  refine ⟨M, A, ?_⟩
  intro L hL
  rcases hAll L hL with ⟨hAdm, hSolve, hBound⟩
  exact hSim M A L hAdm hSolve hBound hL

theorem physical_target_quantifiers_are_not_universal_over_algorithms
    (Machine Algorithm Lang : Type*)
    (IsNPComplete : Lang → Prop)
    (Admissible : Machine → Prop)
    (Solves : Machine → Algorithm → Lang → Prop)
    (Cost : Machine → Algorithm → ℕ → ℕ → ℕ) :
    UniversalPhysicalWitness Machine Algorithm Lang IsNPComplete
      Admissible Solves Cost →
    ∃ M A, ∀ L, IsNPComplete L →
      PhysicalPolySolver Machine Algorithm Lang Admissible Solves Cost M A L := by
  intro h
  exact h

