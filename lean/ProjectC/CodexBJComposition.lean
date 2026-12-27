import ProjectC.CodexGroupBJ
import Mathlib.Tactic

namespace ProjectC

/-!
  Composition theorem for the verified symmetric `(1,1)` sign gadget.

  The Rust torus construction supplies the incidence audit and a non-bipartite
  high-treewidth base graph.  This file proves the semantic core: any odd
  triangle of pairwise-disjoint copies is UNSAT because every copy projects
  exactly to inequality.  It is deliberately not advertised as an NP-hardness
  result; the composed relation is a 2-XOR/parity obstruction.
-/

def bjRel (x z : Bool) : Prop :=
  ∃ a₀ a₁ a₂ b₀ b₁ b₂
      p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂
      h₁ h₂ h₃ h₄ h₅ h₆ : Bool,
      genuineSymmetricSignSat x z a₀ a₁ a₂ b₀ b₁ b₂
        p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ h₁ h₂ h₃ h₄ h₅ h₆

theorem bjRel_iff_ne (x z : Bool) : bjRel x z ↔ x ≠ z := by
  exact genuine_symmetric_sign_projection x z

theorem three_bj_sign_copies_are_unsat :
    ¬ ∃ x y z : Bool, bjRel x y ∧ bjRel y z ∧ bjRel z x := by
  rintro ⟨x, y, z, hxy, hyz, hzx⟩
  have hxy' : x ≠ y := (bjRel_iff_ne x y).mp hxy
  have hyz' : y ≠ z := (bjRel_iff_ne y z).mp hyz
  have hzx' : z ≠ x := (bjRel_iff_ne z x).mp hzx
  cases x <;> cases y <;> cases z <;> simp_all

theorem sign_cycle_unsat_if_three_edge_projections
    (R₁ R₂ R₃ : Bool → Bool → Prop)
    (h₁ : ∀ x y, R₁ x y ↔ x ≠ y)
    (h₂ : ∀ x y, R₂ x y ↔ x ≠ y)
    (h₃ : ∀ x y, R₃ x y ↔ x ≠ y) :
    ¬ ∃ x y z : Bool, R₁ x y ∧ R₂ y z ∧ R₃ z x := by
  rintro ⟨x, y, z, hxy, hyz, hzx⟩
  have hxy' : x ≠ y := (h₁ x y).mp hxy
  have hyz' : y ≠ z := (h₂ y z).mp hyz
  have hzx' : z ≠ x := (h₃ z x).mp hzx
  cases x <;> cases y <;> cases z <;> simp_all

theorem nae3_rejects_three_equal_bits (x : Bool) :
    ¬ cNAEAU x x x = true := by
  cases x <;> decide

theorem sign_network_same_side_nae_is_unsat
    (x y z : Bool) (hxy : x = y) (hyz : y = z)
    (hnae : cNAEAU x y z = true) : False := by
  subst y
  subst z
  exact nae3_rejects_three_equal_bits x hnae

def GraphSignSat {n : ℕ}
    (edges : List (Fin n × Fin n)) (color : Fin n → Bool) : Prop :=
  ∀ e, e ∈ edges → color e.1 ≠ color e.2

def GraphBJRelSat {n : ℕ}
    (edges : List (Fin n × Fin n)) (color : Fin n → Bool) : Prop :=
  ∀ e, e ∈ edges → bjRel (color e.1) (color e.2)

theorem graph_bj_projection_iff_graph_sign_sat
    {n : ℕ} (edges : List (Fin n × Fin n)) (color : Fin n → Bool) :
    GraphBJRelSat edges color ↔ GraphSignSat edges color := by
  constructor
  · intro h e he
    exact (bjRel_iff_ne _ _).mp (h e he)
  · intro h e he
    exact (bjRel_iff_ne _ _).mpr (h e he)

theorem graph_not_bipartite_implies_bj_composition_unsat
    {n : ℕ} (edges : List (Fin n × Fin n))
    (hNoColor : ¬ ∃ color : Fin n → Bool, GraphSignSat edges color) :
    ¬ ∃ color : Fin n → Bool, GraphBJRelSat edges color := by
  intro h
  rcases h with ⟨color, hcolor⟩
  apply hNoColor
  exact ⟨color, (graph_bj_projection_iff_graph_sign_sat edges color).mp hcolor⟩

end ProjectC
