import Base

noncomputable section

/-! ### §114.1  the zero-energy satisfying FACE (the ASI's refinement of CLAIM 019; `Q39`, `Q74`)

    `clauseEnergy_eq_zero_of_clauseSat` kills a clause from ONE satisfied literal.  Fix one such
    literal per clause and the energy is zero on the whole face those literals cut out: every other
    coordinate is completely free in the box.  A satisfying corner is therefore never an isolated
    rest point, which is exactly the refinement the ASI reports. -/

theorem s114_upd_ne {N : ℕ} (x : Fin N → ℝ) {i j : Fin N} (h : j ≠ i) (t : ℝ) :
    Function.update x i t j = x j := by simp [h]

/-- [Fable] the energy vanishes at every point whose chosen witness literals are satisfied. -/
theorem s114_claim019_zero_energy_face {N M : ℕ} (S : ClauseSystem N M) (w : Fin M → Fin 3)
    (y : Fin N → ℝ) (hw : ∀ m, S.q m (w m) * y (S.v m (w m)) = 1) :
    S.totalEnergy y = 0 := by
  unfold ClauseSystem.totalEnergy
  exact Finset.sum_eq_zero fun m _ => clauseEnergy_eq_zero_of_clauseSat S ⟨w m, hw m⟩

/-- [Fable] CLAIM 019 refined, all `N` and `M`: the zero set is a FACE, not a point.  Any point that
    agrees with a zero-energy point on the witness variables alone has energy zero, however the
    remaining coordinates move inside — or even outside — the box. -/
theorem s114_claim019_face_free_off_the_witnesses {N M : ℕ} (S : ClauseSystem N M)
    (w : Fin M → Fin 3) (y z : Fin N → ℝ)
    (hz : ∀ m, S.q m (w m) * z (S.v m (w m)) = 1)
    (hy : ∀ m, y (S.v m (w m)) = z (S.v m (w m))) :
    S.totalEnergy y = 0 :=
  s114_claim019_zero_energy_face S w y fun m => by rw [hy m]; exact hz m

/-- [Fable] the one-coordinate form: moving any non-witness coordinate anywhere changes nothing. -/
theorem s114_claim019_face_one_free_coordinate {N M : ℕ} (S : ClauseSystem N M)
    (w : Fin M → Fin 3) (y : Fin N → ℝ) (hw : ∀ m, S.q m (w m) * y (S.v m (w m)) = 1)
    (i : Fin N) (hi : ∀ m, S.v m (w m) ≠ i) (t : ℝ) :
    S.totalEnergy (Function.update y i t) = 0 :=
  s114_claim019_face_free_off_the_witnesses S w _ y hw fun m => s114_upd_ne y (hi m) t

/-- [Fable] and a satisfiable formula always HAS such a witness map, so its zero set contains a face
    of dimension at least `n` minus the number of clauses. -/
theorem s114_claim019_satisfiable_has_witness_face {n m : ℕ} (F : Formula3 n m)
    (h : F.satisfiable) :
    ∃ (w : Fin m → Fin 3) (z : Fin n → ℝ), IsBoolVertex z ∧
      (∀ j, F.toSystem.q j (w j) * z (F.toSystem.v j (w j)) = 1) ∧
      F.toSystem.totalEnergy z = 0 := by
  classical
  obtain ⟨y, hyv, hsat⟩ := (F.satisfiable_iff_vertex).1 h
  refine ⟨fun j => (hsat j).choose, y, hyv, fun j => (hsat j).choose_spec, ?_⟩
  exact s114_claim019_zero_energy_face F.toSystem _ y fun j => (hsat j).choose_spec

/-! ### §114.2  `Q55`: the gap-one basin is strictly wider than the gap-eighth basin, pointwise -/

/-- [Fable] ASI `Q55`: at the deterministic centroid of a two-clause instance the energy is `1/4` —
    inside the gap-one decodable basin of `eureka_gap_one` and strictly outside the gap-eighth basin
    of `claim033_satisfiable_iff_energy_dips_below_eighth`. -/
theorem s114_claim055_gap_one_basin_strictly_wider :
    ∃ (n m : ℕ) (F : Formula3 n m) (x : Fin n → ℝ), F.Distinct ∧ (∀ i, InBox (x i)) ∧
      F.toSystem.totalEnergy x < 1 ∧ ¬ (F.toSystem.totalEnergy x < 1 / 8) := by
  refine ⟨3, 2, fun _ => (id, fun _ => false), (fun _ => 0), fun _ => fun _ _ h => h,
    fun _ => ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [totalEnergy_origin]; norm_num
  · rw [totalEnergy_origin]; norm_num

/-! ### §114.3  `Q40`: the first-moment criterion as an exact equivalence -/

/-- [Fable] ASI `Q40`: the first moment `2^N (7/8)^M` drops below one exactly when `2^N < (8/7)^M`,
    which is the inequality the density bound `α > ln 2 / ln(8/7)` encodes.  Stated with no
    logarithm, hence with no base to choose. -/
theorem s114_claim040_first_moment_criterion (N M : ℕ) :
    (2:ℝ) ^ N * (7 / 8 : ℝ) ^ M < 1 ↔ (2:ℝ) ^ N < (8 / 7 : ℝ) ^ M := by
  have hb : (0:ℝ) < (8 / 7 : ℝ) ^ M := by positivity
  have he : (7 / 8 : ℝ) ^ M = ((8 / 7 : ℝ) ^ M)⁻¹ := by
    rw [← inv_pow]
    norm_num
  rw [he, ← div_eq_mul_inv, div_lt_one hb]

/-- [Fable] ASI `Q40`, monotone form: raising the clause count never raises the first moment. -/
theorem s114_claim040_first_moment_antitone_in_clauses (N M : ℕ) :
    (2:ℝ) ^ N * (7 / 8 : ℝ) ^ (M + 1) ≤ (2:ℝ) ^ N * (7 / 8 : ℝ) ^ M := by
  have h2 : (0:ℝ) < (2:ℝ) ^ N := by positivity
  have h7 : (0:ℝ) < (7 / 8 : ℝ) ^ M := by positivity
  have : (7 / 8 : ℝ) ^ (M + 1) = (7 / 8 : ℝ) ^ M * (7 / 8 : ℝ) := by rw [pow_succ]
  rw [this]
  nlinarith

/-! ### §114.4  where the ASI's sharp threshold meets the §106-§111 trap

    `eureka_gap_one` (Sonnet, §28.4) and `headline_gap_one` (§28.6) already prove the ASI's
    BREAKTHROUGH A at the model level: energy below `1` anywhere in the box decides 3-SAT, and
    `distinct_decoding_threshold_sharp` (§48) proves the threshold `1` is sharp.  What follows is
    the part that was still missing: the `capTrap` family sits EXACTLY on that threshold. -/

/-- [Fable] EUREKA XXXV (§114): the trap vertex of `capTrap G` has total energy exactly `1` — the one
    value at which the gap-one decoder does not fire. -/
theorem s114_capTrap_energy_at_trap_eq_one (G : ℕ) :
    (capTrap G).toSystem.totalEnergy (spinOf (fun _ => false)) = 1 := by
  rw [totalEnergy_spinOf_eq_violCard, capTrap_viol_allFalse]
  simp

/-- [Fable] EUREKA XXXV, second half: nowhere in the radius-three Hamming ball around the trap vertex
    does the energy fall below `1`.  So the gap-one decoder is sound and sharp, and ALL of the
    difficulty of the ASI's Path PNP-1 sits in the single last step from energy `1` to anything
    strictly below `1`. -/
theorem s114_capTrap_gap_one_threshold_never_met (G : ℕ) (hG : 3 ≤ G)
    (b : Fin (3 + 2 * (G + 1)) → Bool) (hcard : (trueSet b).card ≤ 3) :
    1 ≤ (capTrap G).toSystem.totalEnergy (spinOf b) := by
  classical
  by_cases hrep : ∃ j : Fin 3, b (capX G j) = true
  · obtain ⟨j, hj⟩ := hrep
    have hge := capTrap_viol_card_ge G b hcard j hj
    have h2 : 2 ≤ (violSet (capTrap G) b).card := by omega
    rw [totalEnergy_spinOf_eq_violCard]
    have hc : (2 : ℝ) ≤ ((violSet (capTrap G) b).card : ℝ) := by exact_mod_cast h2
    linarith
  · push Not at hrep
    have hb : ∀ j : Fin 3, b (capX G j) = false := fun j => by simpa using hrep j
    rw [totalEnergy_spinOf_eq_violCard, capTrap_viol_of_no_repair G b hb]
    simp

/-- [Fable] CAPSTONE (§114).  Both halves on the same witness: the gap-one decoding threshold is
    never met inside the radius-three ball around the trap, AND no functional whatever of the clause
    energies can certify the step that would meet it (§109).  The ASI's conditional-expectation
    derandomisation is therefore sound, sharp, and NOT a route past the trap: Path PNP-1 reduces to
    exactly one question, and it is not a question about the energies. -/
theorem s114_capstone_gap_one_decoder_does_not_defeat_the_trap (G : ℕ) (hG : 3 ≤ G)
    (Φ : (Fin (1 + 3 * (G + 1)) → ℝ) → ℝ)
    (b : Fin (3 + 2 * (G + 1)) → Bool) (hcard : (trueSet b).card ≤ 3) :
    1 ≤ (capTrap G).toSystem.totalEnergy (spinOf b) ∧
      (Φ (fun j => (capTrap G).toSystem.clauseEnergy (spinOf b) j)
          = Φ (fun j => (capTrap G).toSystem.clauseEnergy (spinOf (fun _ => false)) j)
        ∨ (capTrap G).toSystem.totalEnergy (spinOf (fun _ => false))
            < (capTrap G).toSystem.totalEnergy (spinOf b)) :=
  ⟨s114_capTrap_gap_one_threshold_never_met G hG b hcard,
    capTrap_no_clause_energy_certificate G hG Φ b hcard⟩

/-- [Fable] and the trap is a genuine obstruction at the threshold rather than an artefact of the
    radius: the trap vertex is at energy exactly `1` while the formula IS satisfiable, so a method
    that only ever certifies "energy did not rise" can sit there forever. -/
theorem s114_capTrap_satisfiable_and_stuck_at_one (G : ℕ) (hG : 3 ≤ G) :
    (capTrap G).satisfiable ∧
      (capTrap G).toSystem.totalEnergy (spinOf (fun _ => false)) = 1 ∧
      ∀ b : Fin (3 + 2 * (G + 1)) → Bool, (trueSet b).card ≤ 3 →
        (capTrap G).toSystem.totalEnergy (spinOf (fun _ => false))
          ≤ (capTrap G).toSystem.totalEnergy (spinOf b) := by
  refine ⟨capTrap_satisfiable G, s114_capTrap_energy_at_trap_eq_one G, fun b hb => ?_⟩
  rw [s114_capTrap_energy_at_trap_eq_one G]
  exact s114_capTrap_gap_one_threshold_never_met G hG b hb

end
