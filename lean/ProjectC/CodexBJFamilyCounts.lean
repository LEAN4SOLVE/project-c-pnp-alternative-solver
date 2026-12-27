import ProjectC.CodexBJComposition
import Mathlib.Tactic

namespace ProjectC

/-!
  Exact arithmetic and semantic bridges for the two finite BJ composition
  families audited by `bj_torus_sign_family.rs` and
  `bj_cubic_bipartite_nae_family.rs`.

  These theorems intentionally separate what is proved here from the graph
  minor claims in the Rust reports.  The count formulas and terminal budget
  are unconditional arithmetic.  A statement that a displayed base graph is
  a minor of the primal graph still needs the explicit contraction certificate
  supplied by the construction, and is not silently inferred below.
-/

theorem bj_edge_replacement_terminal_budget
    (baseDegree : ℕ) (hbase : baseDegree ≤ 3) :
    baseDegree + 1 ≤ 4 := by
  omega

theorem bj_torus_variable_count (L : ℕ) :
    L * L + 20 * (2 * L * L) = 41 * L * L := by
  ring

theorem bj_torus_clause_count (L : ℕ) :
    21 * (2 * L * L) = 42 * L * L := by
  ring

theorem bj_torus_density_cap (L : ℕ) :
    3 * (42 * L * L) ≤ 4 * (41 * L * L) := by
  nlinarith [sq_nonneg (L : ℤ)]

theorem bj_honeycomb_variable_count (S : ℕ) :
    2 * S * S + 20 * (3 * S * S) = 62 * S * S := by
  ring

theorem bj_honeycomb_clause_count (S : ℕ) :
    21 * (3 * S * S) + 1 = 63 * S * S + 1 := by
  ring

theorem bj_honeycomb_density_cap (S : ℕ) (hS : 1 ≤ S) :
    3 * (63 * S * S + 1) ≤ 4 * (62 * S * S) := by
  nlinarith [sq_nonneg (S : ℤ)]

theorem bj_honeycomb_nae_contradiction
    (x y z : Bool) (hxy : x = y) (hyz : y = z)
    (hnae : cNAEAU x y z = true) : False := by
  exact sign_network_same_side_nae_is_unsat x y z hxy hyz hnae

theorem bj_graph_nonbipartite_composition_is_unsat
    {n : ℕ} (edges : List (Fin n × Fin n))
    (hNoColor : ¬ ∃ color : Fin n → Bool, GraphSignSat edges color) :
    ¬ ∃ color : Fin n → Bool, GraphBJRelSat edges color := by
  exact graph_not_bipartite_implies_bj_composition_unsat edges hNoColor

end ProjectC
