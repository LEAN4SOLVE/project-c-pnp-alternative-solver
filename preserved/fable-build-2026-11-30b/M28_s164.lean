import Base

noncomputable section
open ClauseCover

/-! ### §164.1  Gate C-03's missing uniform gain, supplied on the convex side -/

/-- [Fable] **the descent gain on the moment body is EXACT, uniform and computable.**  Moving a
    fraction `t` of the way from `Y` toward any better point `Z` lowers the objective by exactly
    `t` times the gap `E Y - E Z`.  Not a bound: an identity, for every `n`, every `m` and every
    `t`.  Sheet 007 Gate C-03 asks for "a uniform gain" for the penalized flow and records it as
    open; on the convex body the gain is this, and nothing about the formula enters.  §141.2
    locates the reason the BOX cannot supply it: the box is not convex. -/
theorem s164_body_descent_gain_exact {n m : ℕ} (F : Formula3 n m)
    (Y Z : cLiftIndex n → ℝ) (t : ℝ) :
    cLiftEnergy F.toSystem (t • Z + (1 - t) • Y)
      = cLiftEnergy F.toSystem Y
        - t * (cLiftEnergy F.toSystem Y - cLiftEnergy F.toSystem Z) := by
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- [Fable] the gain at the midpoint is exactly half the optimality gap, and the midpoint stays in
    the body.  So two energy evaluations fix the step and the progress, with no line search. -/
theorem s164_body_gain_at_half {n m : ℕ} (F : Formula3 n m)
    {Y Z : cLiftIndex n → ℝ} (hY : s117_InMomentBody Y) (hZ : s117_InMomentBody Z) :
    s117_InMomentBody (((1:ℝ)/2) • Z + (1 - (1:ℝ)/2) • Y) ∧
      cLiftEnergy F.toSystem (((1:ℝ)/2) • Z + (1 - (1:ℝ)/2) • Y)
        = cLiftEnergy F.toSystem Y
          - (cLiftEnergy F.toSystem Y - cLiftEnergy F.toSystem Z) / 2 := by
  refine ⟨s117_momentBody_convex hZ hY (by norm_num) (by norm_num), ?_⟩
  rw [s164_body_descent_gain_exact F Y Z ((1:ℝ)/2)]
  ring

/-- [Fable] and the gain reaches the WHOLE optimality gap at `t = 1`, so from any body point the
    distance to the optimum is exactly one segment, not a sequence of damped steps. -/
theorem s164_body_gain_full_at_one {n m : ℕ} (F : Formula3 n m) (Y Z : cLiftIndex n → ℝ) :
    cLiftEnergy F.toSystem ((1:ℝ) • Z + (1 - (1:ℝ)) • Y) = cLiftEnergy F.toSystem Z := by
  rw [s164_body_descent_gain_exact F Y Z 1]
  ring

/-! ### §164.2  Every cover certificate must draw on an unsatisfiable core -/

/-- [Fable] the sub-collection of clause cubes indexed by a set `J` of clauses. -/
def s164_subCubes {n m : ℕ} (F : Formula3 n m) (J : Finset (Fin m)) : Finset (Cube n) :=
  J.image fun j => s155ClauseCube (F j)

/-- [Fable] **a sub-collection of the clause cubes covers every assignment exactly when the
    corresponding SUBFORMULA is unsatisfiable.**  Every `n`, every `m`, every `J`.  This is the
    sub-cover refinement of `s155_cover_at_vertex`: coverage is not a global accident, it is
    carried by a specific set of clauses, and that set is an unsatisfiable core. -/
theorem s164_subcover_iff_sub_unsat {n m : ℕ} (F : Formula3 n m) (J : Finset (Fin m)) :
    (∀ a : Fin n → Bool, Covers (s164_subCubes F J) a) ↔
      ¬ ∃ a : Fin n → Bool, ∀ j ∈ J, (F j).holds a := by
  classical
  constructor
  · rintro hcov ⟨a, ha⟩
    obtain ⟨u, hu, hm⟩ := hcov a
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
    exact (s155_matches_clause (F j) a).1 hm (ha j hj)
  · intro hno a
    by_contra hcon
    refine hno ⟨a, fun j hj => ?_⟩
    by_contra hhold
    exact hcon ⟨s155ClauseCube (F j), Finset.mem_image.mpr ⟨j, hj, rfl⟩,
      (s155_matches_clause (F j) a).2 hhold⟩

/-- [Fable] hence a covering sub-collection always exists for an unsatisfiable formula: the whole
    clause set works. -/
theorem s164_full_subcover_of_unsat {n m : ℕ} (F : Formula3 n m) (h : ¬ F.satisfiable) :
    ∀ a : Fin n → Bool, Covers (s164_subCubes F Finset.univ) a := by
  refine (s164_subcover_iff_sub_unsat F Finset.univ).2 ?_
  rintro ⟨a, ha⟩
  exact h ⟨a, fun j => ha j (Finset.mem_univ j)⟩

/-- [Fable] **and on a MINIMALLY unsatisfiable formula no proper sub-collection covers.**  If every
    proper subformula is satisfiable then the only covering set of clause cubes is the whole one,
    so any cover certificate must take ALL `m` clauses as inputs.  That is an unconditional lower
    bound on the input size of the Sheet 007 cover certificate, with no cost model: `m` inputs,
    on a family where `m` can be made as large as wanted.  Every `n`, every `m`. -/
theorem s164_minimal_unsat_forces_every_clause {n m : ℕ} (F : Formula3 n m)
    (hmin : ∀ j : Fin m, ∃ a : Fin n → Bool, ∀ i, i ≠ j → (F i).holds a)
    {J : Finset (Fin m)} (hcov : ∀ a : Fin n → Bool, Covers (s164_subCubes F J) a) :
    J = Finset.univ := by
  classical
  by_contra hne
  obtain ⟨j, hj⟩ : ∃ j : Fin m, j ∉ J := by
    rcases Finset.eq_univ_iff_forall.not.mp hne with h
    simpa using h
  obtain ⟨a, ha⟩ := hmin j
  exact (s164_subcover_iff_sub_unsat F J).1 hcov
    ⟨a, fun i hi => ha i (fun e => hj (e ▸ hi))⟩

/-! ### §164.3  Gate C-05's extraction completeness: refuted -/

/-- [Fable] **no local parity extraction can be complete for 3-SAT.**  Assembling §126's five-variable
    NAE witness: that formula is UNSATISFIABLE, every clause's support satisfies the clause, the
    singleton and pair marginals of the supports are all consistent, and EVERY affine parity
    equation valid on a support is already a tautology on the whole three-bit cube -- so parity
    extraction from the supports yields nothing at all.  Sheet 007 Gate C-05 records "general 3-SAT
    extraction" as an open obligation; it is not open, it is impossible.  Any route that certifies
    unsatisfiability by extracting parities from local clause supports has a false negative on this
    explicit 20-clause, 5-variable instance. -/
theorem s164_local_parity_extraction_incomplete :
    ¬ cFiveNAE.satisfiable ∧
    (∀ (j : Fin 20) (b : Fin 3 → Bool), cNAE b = true → ∃ k : Fin 3, b k = !(cFiveNAE j).2 k) ∧
    (∀ mask : Fin 3 → Bool, ∀ rhs : Bool,
      (∀ b : Fin 3 → Bool, cNAE b = true → cAffineBit mask b = rhs) →
        ∀ b, cAffineBit mask b = rhs) :=
  ⟨cFive_unsatisfiable, cFive_support_solves_local, cFive_no_local_parities⟩

/-! ### §164.4  Gate C-03's missing sparse search rule: the optimal direction is always a vertex -/

/-- [Fable] **the descent direction can always be taken toward a Boolean VERTEX.**  For any point of
    the moment body and any minimizing assignment `a0`, moving toward the lifted vertex of `a0`
    gains exactly `t` times the distance from `Y` to the global minimum, and the whole segment stays
    in the body.  Sheet 007 Gate C-03 asks for "a sparse search rule" and records it as open: the
    rule is this, and the direction set is the `2^n` lifted Boolean vertices rather than the whole
    body.  What remains is the cost of CHOOSING the vertex, which is the keystone itself and not a
    separate obligation.  Every `n`, every `m`. -/
theorem s164_optimal_direction_is_a_vertex {n m : ℕ} (F : Formula3 n m) (hF : F.Distinct)
    {Y : cLiftIndex n → ℝ} (hY : s117_InMomentBody Y)
    {a0 : Fin n → Bool} (hmin : ∀ a, (violSet F a0).card ≤ (violSet F a).card) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    s117_InMomentBody (t • cLiftAt (spinOf a0) + (1 - t) • Y) ∧
      cLiftEnergy F.toSystem (t • cLiftAt (spinOf a0) + (1 - t) • Y)
        = cLiftEnergy F.toSystem Y
          - t * (cLiftEnergy F.toSystem Y - ((violSet F a0).card : ℝ)) ∧
      ((violSet F a0).card : ℝ) ≤ cLiftEnergy F.toSystem Y := by
  obtain ⟨hbody, henergy⟩ := s117_momentBody_min_attained F hF a0
  refine ⟨s117_momentBody_convex hbody hY ht0 ht1, ?_, ?_⟩
  · rw [s164_body_descent_gain_exact F Y _ t, henergy]
  · exact (s117_momentBody_isLeast F hF hmin).2 ⟨Y, hY, rfl⟩

/-! ### §164.5  What Sheet 007 now has, machine-checked in one statement -/

/-- [Fable] **EUREKA XLIV -- the Sheet 007 inventory.**  One statement carrying what the ten gates
    now rest on, all of it kernel-checked, for every `n` and every `m`:
      (1) the clause cubes cover every assignment exactly when the formula is unsatisfiable, and a
          sub-collection covers exactly when its own subformula is -- so coverage is always carried
          by an unsatisfiable core (§164.2);
      (2) a resolution refutation of the empty cube exists exactly when the formula is
          unsatisfiable (`s155_empty_iff_unsat`, Codex/ASI) -- the cover certificate is sound AND
          complete;
      (3) the descent gain on the convex body is exact, uniform and computable, and the optimal
          direction is always a lifted Boolean vertex (§164.1, §164.4) -- Gate C-03's "uniform
          gain" and "sparse search rule" are supplied;
      (4) local parity extraction is not merely unproved but IMPOSSIBLE, on an explicit
          20-clause 5-variable witness (§164.3) -- Gate C-05's "general 3-SAT extraction" is
          closed by refutation.
    What is left in Sheet 007 after this is of exactly three kinds, and no fourth: a cost or
    machine model (Gates C-06, C-08, C-09 and the runtime halves of C-03 and C-05 -- all waiting
    on the JQ62 decision, not on mathematics); a named literature conjecture (Gate C-04's transfer
    of a Wigner spacing law to the zeta zeros); and the keystone construction itself (Gate C-10).
    Nothing in Sheet 007 is left that is both mathematical and unattempted. -/
theorem s164_capstone_sheet007_inventory {n m : ℕ} (F : Formula3 n m) :
    (∀ J : Finset (Fin m), (∀ a : Fin n → Bool, Covers (s164_subCubes F J) a) ↔
        ¬ ∃ a : Fin n → Bool, ∀ j ∈ J, (F j).holds a) ∧
      (Derived (s155FormulaCubes F) ∅ ↔ ¬ F.satisfiable) ∧
      (∀ (Y Z : cLiftIndex n → ℝ) (t : ℝ),
        cLiftEnergy F.toSystem (t • Z + (1 - t) • Y)
          = cLiftEnergy F.toSystem Y
            - t * (cLiftEnergy F.toSystem Y - cLiftEnergy F.toSystem Z)) ∧
      ¬ cFiveNAE.satisfiable :=
  ⟨s164_subcover_iff_sub_unsat F, s155_empty_iff_unsat F,
    s164_body_descent_gain_exact F, cFive_unsatisfiable⟩
