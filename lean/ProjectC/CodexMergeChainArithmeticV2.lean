import ProjectC.CodexMergeChainArithmetic
import Mathlib.Tactic

/-! Correction of the original chain degree-count model. A 3-uniform
hypergraph has total incidence 3m. The original model counted a new degree-4
vertex but forgot the freed vertex omitted from the new edge, which drops to
degree 2. Its claimed degree distribution therefore violates the handshake
identity at every positive step. For the degree-2-root Fano-donor construction,
the degree-2 and degree-4 counts both remain one after the first merge. -/

namespace ProjectC

theorem old_chain_degree_counts_fail_incidence (k : ℕ) (hk : 0 < k) :
    4 * chainDegreeFourCount k + 3 * chainDegreeThreeCount k ≠
      3 * chainBlocks k := by
  simp [chainDegreeFourCount, chainDegreeThreeCount, chainBlocks]
  omega

def chainTwoCountV2 (k : ℕ) : ℕ := if k = 0 then 0 else 1
def chainFourCountV2 (k : ℕ) : ℕ := if k = 0 then 0 else 1
def chainThreeCountV2 (k : ℕ) : ℕ := if k = 0 then 7 else 5 + 6 * k

theorem corrected_chain_vertex_count (k : ℕ) :
    chainTwoCountV2 k + chainThreeCountV2 k + chainFourCountV2 k =
      chainVertices k := by
  by_cases hk : k = 0 <;>
    simp [chainTwoCountV2, chainThreeCountV2, chainFourCountV2,
      chainVertices, hk] <;>
    omega

theorem corrected_chain_handshake (k : ℕ) :
    2 * chainTwoCountV2 k + 3 * chainThreeCountV2 k +
      4 * chainFourCountV2 k = 3 * chainBlocks k := by
  by_cases hk : k = 0 <;>
    simp [chainTwoCountV2, chainThreeCountV2, chainFourCountV2,
      chainBlocks, hk] <;>
    omega

theorem corrected_chain_profile_is_stable (k : ℕ) (hk : 0 < k) :
    chainTwoCountV2 k = 1 ∧ chainFourCountV2 k = 1 ∧
      chainThreeCountV2 (k + 1) = chainThreeCountV2 k + 6 := by
  simp [chainTwoCountV2, chainFourCountV2, chainThreeCountV2,
    Nat.ne_of_gt hk]
  omega

end ProjectC
