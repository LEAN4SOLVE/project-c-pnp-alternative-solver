import Mathlib.Tactic

/-! A source theorem may establish NP-hardness on the equality boundary
`3m = 4n`, while the project target is the larger degree-at-most-four class.
Replacing the target's `≤` with `=` would silently delete valid instances,
including every positive-size member of the Fano-donor chain, where `m=n`.
The equality subclass is sufficient for a hardness reduction into the larger
class; it is not the definition of the larger class. -/

namespace ProjectC

theorem equal_vertex_edge_count_is_strictly_below_occurrence_boundary
    (n : ℕ) (hn : 0 < n) :
    3 * n < 4 * n := by
  omega

theorem fano_is_inside_density_cap_but_off_boundary :
    3 * 7 ≤ 4 * 7 ∧ 3 * 7 ≠ 4 * 7 := by
  decide

theorem every_fano_donor_chain_size_is_off_boundary (k : ℕ) :
    3 * (7 + 6 * k) < 4 * (7 + 6 * k) := by
  omega

end ProjectC
