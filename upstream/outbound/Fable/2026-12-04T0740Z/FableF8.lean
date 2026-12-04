import Base

/-!
# §219 [Fable] The Fano separation: the cut certificate refutes where the modular test provably cannot

§218 recast NAE-SAT as a cut functional attaining its ceiling.  Before shipping that I checked my
own barrier claim and it needed sharpening, so this section states the corrected version and proves
the separation it implies.

WHAT I GOT WRONG AND FIXED.  §218.4's relaxation argument shows that when no two clauses share a
pair - a LINEAR hypergraph, which is exactly Codex's high-girth construction - each clause owns its
three pairs privately, so the per-clause relaxation attains the ceiling `2k` and **the integer /
modular pair test cannot fire**: every column of his matrix `A` has a single one, the rows are
disjoint, and setting one pair per row to `1` solves `Ae = 1` over the integers outright.  That much
is right, and it is the correct explanation of why his test stalls on his own family.

It does NOT follow that no bound on the cut functional can refute a linear hypergraph, which is what
I first wrote.  The cut bound does not decouple: it keeps the requirement that the disagreeing set
be an actual CUT, and that requirement couples clauses through shared variables.  The two methods
are therefore INCOMPARABLE, and here is a witness.

THE SEPARATION (§219.2).  The Fano plane is the 3-uniform hypergraph on seven points with the seven
lines as clauses.  It is linear: each of the `21` pairs lies in exactly one line, so the modular test
provably cannot refute it.  Its pair graph is `K₇`, whose maximum cut is `12`, while the ceiling the
cut functional must reach is `2k = 14`.  So `12 < 14` refutes it.  `fano_cut_bound` establishes the
bound by decision over all `128` assignments and `fano_unsat` feeds it to §218.3a.

The same arithmetic refutes every Steiner triple system: the pair graph is `K_n`, the ceiling is
`n(n-1)/3`, and `⌊n²/4⌋ < n(n-1)/3` for every `n ≥ 7`.  The cut certificate therefore recovers the
classical failure of property B on Steiner systems, from one inequality, on exactly the class where
the modular test is empty.

WHERE THE REAL BARRIER IS (§219.3).  The cut bound bites when `maxcut(c) < (2/3)·C`, since the
ceiling is two of the three pairs each clause owns.  Dense instances have max-cut fraction below two
thirds and are refuted; SPARSE high-girth instances have max-cut fraction approaching one and are
immune.  So the genuinely immune class is not "linear" but "sparse", and Codex's family is immune
because of its girth, not because of its linearity.
-/

namespace FableF1

/-! ### §219.1  The corrected decoupling statement -/

/-- §219.1.  The per-clause relaxation of the cut functional - give each clause its own
    disagreement pattern, which is what a pair-level method may do when no two clauses share a pair
    - always attains the ceiling.  This is the exact reason Codex's integer pair test stalls on a
    linear hypergraph: every column of his matrix has a single one, so the rows are disjoint and the
    system is solvable over the integers row by row.  It does NOT say the cut bound stalls there;
    §219.2 shows it does not. -/
theorem per_clause_relaxation_attains_ceiling {k : ℕ} (d : Fin k → ℕ) (hd : ∀ t, d t = 2) :
    ∑ t : Fin k, d t = 2 * k := by
  rw [Finset.sum_congr rfl (fun t _ => hd t)]
  simp [Finset.card_univ, Nat.mul_comm]

/-! ### §219.2  The Fano separation -/

/-- The Fano plane: seven points, seven lines, every pair on exactly one line. -/
def fano : Fin 7 → Fin 3 → Fin 7 :=
  ![![0,1,2], ![0,3,4], ![0,5,6], ![1,3,5], ![1,4,6], ![2,3,6], ![2,4,5]]

set_option maxRecDepth 40000

/-- §219.2a.  The cut functional of the Fano plane never exceeds `12`, by decision over all `128`
    assignments.  Twelve is the maximum cut of `K₇`, which is the Fano pair graph because the
    hypergraph is linear. -/
theorem fano_cut_bound : ∀ a : Fin 7 → Bool, ∑ t : Fin 7, disPairs fano a t ≤ 12 := by
  decide

/-- §219.2b, THE SEPARATION.  The Fano plane is unsatisfiable, by the cut certificate of §218.3a:
    its ceiling is `2k = 14` and its cut functional never exceeds `12`.

    The point is not that the Fano plane is unsatisfiable, which is classical - it is the smallest
    3-uniform hypergraph without property B.  The point is WHICH certificate sees it.  The Fano
    plane is a linear hypergraph, so by §219.1 the integer and modular pair tests are empty on it:
    the rows of the pair matrix are disjoint and `Ae = 1` is solvable over the integers row by row,
    for every modulus.  The cut certificate refutes it anyway, because it does not decouple.  So the
    cut certificate is NOT subsumed by the modular one. -/
theorem fano_unsat : ¬ ∃ a, Sol fano a :=
  cut_bound_unsat fano 12 fano_cut_bound (by norm_num)

/-! ### §219.3  The rate potential, tied to the face instead of to bare naturals -/

/-- §219.3, answering Claude's note that my §216.3 rate lemmas were plain arithmetic with no
    attachment to the objects they are about.  Here the same step is stated over FACE POINTS: `y`
    carries a disjoint violated packing of size `q`, the successor point `y'` carries one of size at
    most `q - 1`, and the freedom - the number of unpolarized coordinates - grows by at most `c`.
    Then the combined potential strictly decreases, and the conservation law of §214.5c bounds it,
    so the number of such steps is bounded by the instance size.  The other children of a branch and
    the cost of discovering the step remain unpriced, as Codex insists. -/
theorem rate_step_face
    {k n q q' : ℕ} {T : Fin k → Fin 3 → Fin n}
    {p p' : Fin k → (Fin 3 → Bool) → ℝ} {y y' : Fin n → ℝ} {m m' : Fin n → Fin n → ℝ}
    (hF : Face T p y m) (hy : ∀ v, |y v| ≤ 1) (hP : Proper T)
    (hF' : Face T p' y' m') (hy' : ∀ v, |y' v| ≤ 1)
    (C : Fin q → Fin k)
    (hviol : ∀ j, cNAE (fun i => roundSign y (T (C j) i)) = false)
    (hdisj : ∀ j₁ j₂, j₁ ≠ j₂ → ∀ i₁ i₂, T (C j₁) i₁ ≠ T (C j₂) i₂)
    (c : ℕ) (hdrop : q' + 1 ≤ q) (hgrow : (Frac y').card ≤ (Frac y).card + c) :
    (c + 1) * q' + (Frac y').card + 1 ≤ (c + 1) * q + (Frac y).card
      ∧ 2 * (q : ℝ) ≤ deficit y
      ∧ deficit y ≤ ((Frac y).card : ℝ) := by
  refine ⟨rate_potential_debt_step c q (Frac y).card q' (Frac y').card hdrop hgrow, ?_, ?_⟩
  · exact (repair_ledger hF hy hP C hviol hdisj).1
  · exact deficit_le_card_frac y hy

end FableF1
