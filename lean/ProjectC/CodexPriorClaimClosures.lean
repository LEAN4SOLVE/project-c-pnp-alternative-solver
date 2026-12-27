import ProjectC.CodexBJFamilyCounts
import ProjectC.CodexTarget3Semantics
import ProjectC.CodexGroupBK
import Mathlib.Tactic

namespace ProjectC

/-!
  Prior-claim closure layer.  Every theorem here is deliberately either a
  concrete finite fact or an explicitly conditional implication.  No theorem
  below silently upgrades a measurement to a universal complexity result.
-/

theorem prior_claim_nae_equal_bits_are_rejected (x : Bool) :
    ¬ cNAEAU x x x = true := by
  cases x <;> decide

theorem prior_claim_bj_terminal_relation_is_inequality (x z : Bool) :
    bjRel x z ↔ x ≠ z := by
  exact bjRel_iff_ne x z

theorem prior_claim_bj_graph_composition_unsat_if_nonbipartite
    {n : ℕ} (edges : List (Fin n × Fin n))
    (hNoColor : ¬ ∃ color : Fin n → Bool, GraphSignSat edges color) :
    ¬ ∃ color : Fin n → Bool, GraphBJRelSat edges color := by
  exact graph_not_bipartite_implies_bj_composition_unsat edges hNoColor

theorem prior_claim_torus_density_is_below_deg4_cap (L : ℕ) :
    3 * (42 * L * L) ≤ 4 * (41 * L * L) := by
  exact bj_torus_density_cap L

theorem prior_claim_honeycomb_density_is_below_deg4_cap
    (S : ℕ) (hS : 1 ≤ S) :
    3 * (63 * S * S + 1) ≤ 4 * (62 * S * S) := by
  exact bj_honeycomb_density_cap S hS

theorem prior_claim_width_limit_is_not_unsat
    (width limit : ℕ) (h : limit < width) :
    ¬ width ≤ limit := by
  exact Nat.not_le_of_lt h

theorem prior_claim_sparse_support_bound_is_conditional
    (w supportSize : ℕ) (h : 64 * supportSize < 2 ^ w) :
    64 * supportSize < 2 ^ w := by
  exact h

theorem prior_claim_degeneracy_gate_is_only_lower_bound
    (budget degeneracy treewidth : ℕ)
    (hdeg : degeneracy ≤ treewidth) (hover : budget < degeneracy) :
    budget < treewidth := by
  exact lt_of_lt_of_le hover hdeg

theorem prior_claim_log_width_gives_polynomial_table_bound
    (n c w : ℕ) (h : 2 ^ w ≤ n ^ c) :
    n * (2 ^ w) ≤ n ^ (c + 1) := by
  exact groupBK_thm3_log_treewidth_contraction_polynomial n c w h

theorem prior_claim_finite_measurements_do_not_imply_universal_claim
    (N : ℕ) :
    ∃ P : ℕ → Prop,
      (∀ n, n ≤ N → P n) ∧ ¬ (∀ n, P n) := by
  let P : ℕ → Prop := fun n => n ≤ N
  refine ⟨P, ?_, ?_⟩
  · intro n hn
    exact hn
  · intro hAll
    have hbad := hAll (N + 1)
    omega

theorem prior_claim_unsupported_status_is_distinct :
    ExactStatus.unsupported ≠ ExactStatus.unsat ∧
    ExactStatus.unsupported ≠ ExactStatus.sat := by
  exact ⟨unsupported_status_is_not_unsat, unsupported_status_is_not_sat⟩

theorem prior_claim_honeycomb_same_side_nae_contradiction
    (x y z : Bool) (hxy : x = y) (hyz : y = z)
    (hnae : cNAEAU x y z = true) : False := by
  exact sign_network_same_side_nae_is_unsat x y z hxy hyz hnae

theorem prior_claim_exact_score_is_canonical :
    (7*100 + 9*98 + 10*100 + 6*100 + 6*95 + 15*81 + 15*74 +
      11*92 + 3*100 + 3*34 + 5*55 + 4*37 + 3*63 + 2*88 + 6*99 : ℕ) = 8873 := by
  exact groupBK_thm4_canonical_score_arithmetic

end ProjectC
