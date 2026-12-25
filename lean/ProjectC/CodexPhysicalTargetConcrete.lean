import ProjectC
import ProjectC.CodexPhysicalPoly

/-!
Concrete language-typed physical target.

The earlier abstract framework used an arbitrary `Lang` type. This version
pins languages to the actual Project C object `List Bool -> Prop`, so the
simulation bridge concludes `InClassP L` for the real language rather than a
placeholder proposition.
-/

def ConcretePhysicalPolySolver (Machine Algorithm : Type*)
    (IsNPComplete : (List Bool → Prop) → Prop)
    (Admissible : Machine → Prop)
    (Solves : Machine → Algorithm → (List Bool → Prop) → Prop)
    (Cost : Machine → Algorithm → ℕ → ℕ → ℕ)
    (M : Machine) (A : Algorithm) (L : List Bool → Prop) : Prop :=
  IsNPComplete L ∧ Admissible M ∧ Solves M A L ∧
    PolyResourceBound (Cost M A)

def ConcreteUniversalPhysicalWitness (Machine Algorithm : Type*)
    (IsNPComplete : (List Bool → Prop) → Prop)
    (Admissible : Machine → Prop)
    (Solves : Machine → Algorithm → (List Bool → Prop) → Prop)
    (Cost : Machine → Algorithm → ℕ → ℕ → ℕ) : Prop :=
  ∃ M : Machine, ∃ A : Algorithm,
    ∀ L : List Bool → Prop, IsNPComplete L →
      ConcretePhysicalPolySolver Machine Algorithm IsNPComplete
        Admissible Solves Cost M A L

def ConcreteUniversalSimulation (Machine Algorithm : Type*)
    (IsNPComplete : (List Bool → Prop) → Prop)
    (Admissible : Machine → Prop)
    (Solves : Machine → Algorithm → (List Bool → Prop) → Prop)
    (Cost : Machine → Algorithm → ℕ → ℕ → ℕ) : Prop :=
  ∀ M A L, Admissible M → Solves M A L →
    PolyResourceBound (Cost M A) → IsNPComplete L → InClassP L

theorem concrete_physical_target_projects_to_real_inclassp
    (Machine Algorithm : Type*)
    (IsNPComplete : (List Bool → Prop) → Prop)
    (Admissible : Machine → Prop)
    (Solves : Machine → Algorithm → (List Bool → Prop) → Prop)
    (Cost : Machine → Algorithm → ℕ → ℕ → ℕ)
    (hW : ConcreteUniversalPhysicalWitness Machine Algorithm IsNPComplete
      Admissible Solves Cost)
    (hSim : ConcreteUniversalSimulation Machine Algorithm IsNPComplete
      Admissible Solves Cost) :
    ∃ _M : Machine, ∃ _A : Algorithm,
      ∀ L : List Bool → Prop, IsNPComplete L → InClassP L := by
  rcases hW with ⟨M, A, hAll⟩
  refine ⟨M, A, ?_⟩
  intro L hL
  rcases hAll L hL with ⟨_, hAdm, hSolve, hCost⟩
  exact hSim M A L hAdm hSolve hCost hL
