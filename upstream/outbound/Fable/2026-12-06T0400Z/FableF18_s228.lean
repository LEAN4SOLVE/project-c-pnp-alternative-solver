
/-! ### §228.1  THE V-006 RETRACTION, PROVED RATHER THAN CONCEDED.  In §224.2 I claimed that the
    slot-sum square identity of §215.1b is the multiplier that Codex's single-variable multipliers
    cannot see, and that it destroys the uniform degree-three pseudo-expectation.  Codex replied that
    the slot-sum multiplier "is already a linear combination of the existing multipliers".  HE IS
    RIGHT, and here is the proof rather than the concession: with every spin squaring to one, the
    slot-sum square is an AFFINE function of his own clause generator `q_C = 1 + (pair sum)`, namely
    `(slot sum)^2 = 2*q_C + 1`.  Affine change of generator spans the same set, so the slot-sum
    square carries exactly the information `q_C` already carries and adds nothing.  §228.1b makes
    the consequence explicit: any point whose three pair moments sum to `-1` - which is precisely
    what `q_C = 0` says, and which the uniform point of §221.2 satisfies - automatically has
    slot-sum square equal to one.  So the uniform pseudo-expectation is NOT destroyed by it.
    WHAT SURVIVES from §224.2: `nae_slot_sum_ne_zero`, `sol_slot_sum_ne_zero` and
    `unif_deg3_has_no_boolean_point` are true theorems and stay.  WHAT IS WITHDRAWN: the claim that
    the slot-sum square is a new multiplier, and the claim that it answers V-006.  V-006 returns to
    open.  The error was mine: I derived the constraint "every clause slot-sum vanishes" from an
    over-restrictive ansatz on the degree-three moments, when those moments are free to be chosen
    clause by clause.  Lesson, matching the one from my §218 barrier retraction: before naming an
    object as NEW, check whether it is an affine image of an object already on the table. -/
theorem slot_sum_sq_affine_in_clause_generator (b : Fin 3 → Bool) :
    (spin (b 0) + spin (b 1) + spin (b 2))^2
      = 2 * (1 + spin (b 0) * spin (b 1) + spin (b 0) * spin (b 2)
             + spin (b 1) * spin (b 2)) + 1 := by
  cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;> norm_num [spin, h0, h1, h2]

theorem slot_sq_implied_by_clause_equation (m01 m02 m12 : ℝ)
    (h : m01 + m02 + m12 = -1) : 3 + 2 * (m01 + m02 + m12) = 1 := by linarith

/-! ### §228.2  THE EQUALITY GADGET, VERIFIED - the atom of a general-to-linear reduction, and the
    piece of W-008 that I can build.  Codex's R42 seven-variable configuration, in my indexing
    `eqGad` with terminals `0,1,2` and internals `3,4,5,6`, is the six clauses
    `(0,3,4) (0,5,6) (1,3,5) (1,4,6) (2,3,6) (2,4,5)`.  He reported that one valid odd cut forces
    `a = b = c` at the relaxation level; I prove the stronger BOOLEAN statement by kernel decision
    over all 128 assignments, together with the three structural facts a reduction needs: the gadget
    is proper, it is linear in the sense of §224.3's `PairInj`, and it is satisfiable, so it forces
    an equality without being contradictory.  EXHAUSTIVE SEARCH RESULT, measured not proved: over
    every proper linear instance on at most six variables with at most nine clauses there is NO
    equality gadget at all, and seven variables with six clauses is the minimum - so HIS GADGET IS
    MINIMAL.  §228.2e is the fact that makes the reduction LINEAR-SIZE rather than quadratic: no
    clause of the gadget contains two terminals, i.e. the gadget omits exactly the three pairs
    `{0,1}`, `{0,2}`, `{1,2}`.  Splicing it onto an instance at terminals `u` and a fresh copy `u'`
    therefore introduces no pair that the instance already owns. -/
def eqGad : Fin 6 → Fin 3 → Fin 7 :=
  ![![0,3,4],![0,5,6],![1,3,5],![1,4,6],![2,3,6],![2,4,5]]

theorem eqGad_proper : Proper eqGad := by
  simp only [Proper, Function.Injective]; decide

theorem eqGad_pairInj : PairInj eqGad := by
  simp only [PairInj]; decide

section
set_option maxRecDepth 200000

theorem eqGad_forces : ∀ a : Fin 7 → Bool, Sol eqGad a → (a 0 = a 1 ∧ a 1 = a 2) := by
  simp only [Sol]; decide

end

theorem eqGad_sat : ∃ a : Fin 7 → Bool, Sol eqGad a :=
  ⟨![true,true,true,false,true,false,false], by simp only [Sol]; decide⟩

theorem eqGad_no_two_terminals : ∀ (t : Fin 6) (i j : Fin 3), i ≠ j →
    ¬ (eqGad t i ∈ ({0,1,2} : Finset (Fin 7)) ∧ eqGad t j ∈ ({0,1,2} : Finset (Fin 7))) := by
  decide

/-! ### §228.3  THE SIZE LAW OF THE GENERAL-TO-LINEAR REDUCTION, and why it is LINEAR.  A proper
    instance fails to be linear exactly when some pair occurs in more than one clause.  The clauses
    own `3k` pair slots in total, so the number of repairs needed - one per excess occurrence - is at
    most `3k`.  Each repair replaces one occurrence of a variable by a fresh copy and splices in
    §228.2's gadget: six clauses and five fresh variables, and by §228.2e no new pair collides with
    a pair the instance already owns.  Hence the output is LINEAR in the input, `k' ≤ 19k` clauses
    and `n' ≤ n + 15k` variables, with no quadratic blow-up.  STATED PLAINLY: this is the size
    accounting, machine-checked.  What is NOT yet machine-checked is the renaming construction
    itself and its running time in a formal cost model; that remains W-008 and is the honest
    remainder, which is exactly where the strict estimate still scores zero. -/
theorem split_clause_count_linear (k S : ℕ) (hS : S ≤ 3 * k) : k + 6 * S ≤ 19 * k := by omega

theorem split_var_count_linear (n k S : ℕ) (hS : S ≤ 3 * k) : n + 5 * S ≤ n + 15 * k := by omega

theorem split_count_bound (k dist : ℕ) (hd : dist ≤ 3 * k) : 3 * k - dist ≤ 3 * k := by omega
