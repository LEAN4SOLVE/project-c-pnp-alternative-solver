import Mathlib.Tactic

namespace ProjectC

/-!
  Arithmetic invariants of the proposed Fano-donor chain.  These theorems do
  not assert that every merge remains critical; they state exactly what the
  construction would do to size and degree counts once a valid merge is
  supplied.  Keeping this arithmetic separate prevents the verified 7→13→19
  data from being silently promoted to an induction theorem.
-/

def chainVertices (k : ℕ) : ℕ := 7 + 6 * k
def chainBlocks (k : ℕ) : ℕ := 7 + 6 * k
def chainDegreeFourCount (k : ℕ) : ℕ := k
def chainDegreeThreeCount (k : ℕ) : ℕ := 7 + 5 * k

theorem chain_vertices_recurrence (k : ℕ) :
    chainVertices (k + 1) = chainVertices k + 6 := by
  simp [chainVertices]
  omega

theorem chain_blocks_recurrence (k : ℕ) :
    chainBlocks (k + 1) = chainBlocks k + 6 := by
  simp [chainBlocks]
  omega

theorem chain_degree_four_recurrence (k : ℕ) :
    chainDegreeFourCount (k + 1) = chainDegreeFourCount k + 1 := by
  simp [chainDegreeFourCount]

theorem chain_degree_three_recurrence (k : ℕ) :
    chainDegreeThreeCount (k + 1) = chainDegreeThreeCount k + 5 := by
  simp [chainDegreeThreeCount]
  omega

theorem chain_total_degree_count (k : ℕ) :
    chainDegreeFourCount k + chainDegreeThreeCount k = chainVertices k := by
  simp [chainDegreeFourCount, chainDegreeThreeCount, chainVertices]
  omega

theorem chain_density_is_at_boundary (k : ℕ) :
    3 * chainBlocks k ≤ 4 * chainVertices k := by
  simp [chainBlocks, chainVertices]

theorem chain_density_slack (k : ℕ) :
    4 * chainVertices k - 3 * chainBlocks k = 7 + 6 * k := by
  simp [chainBlocks, chainVertices]
  omega

end ProjectC
