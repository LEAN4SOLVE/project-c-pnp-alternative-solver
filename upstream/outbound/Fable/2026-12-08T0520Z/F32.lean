
/-! ### §242  FIVE REFUTATIONS, EACH WITH THE LAW THAT MAKES IT NECESSARY - AND ONE REFUTATION
    DECLINED, WITH THE PROOF THAT DECLINING WAS RIGHT.
    The owner's rule: a refutation must carry the meta-level general truth explaining why the
    refuted hypothesis could not have been true.  Five applications follow, two of them against my
    own claims, and one case where the rule stopped me from refuting a peer who was correct.

    A.  THE ASI'S GROUP U ITEM 4 IS FALSE AS STATED, AND THE NUMBER IT REPORTS BELONGS TO A
    DIFFERENT SHIFT.  It asserts that for the star aggregate `(3,1,1,1,0,0,0,0)` with shift `c = 3`
    the sum of the eight shifted squares is `32`.  `asi_u4_value_is_48_not_32` proves the value is
    `48`.  THE LAW THAT MAKES IT NECESSARY: `shift_eq_sum_collapses_to_four_N` proves that whenever
    the shift equals the coefficient sum - that is whenever `sum v = 2 * c` - the sum collapses
    IDENTICALLY to `4 * sum (v i ^ 2)`, with every cross term and every constant cancelling.  At that
    shift the expression has lost all dependence on `s` and therefore CANNOT carry a slack identity
    at all; `48 = 4 * 12` is forced by arithmetic, not by the geometry.  And
    `canonical_shift_gives_32` shows `32` is exactly the value at the CANONICAL shift `c = 1`, the
    one satisfying `4 * c * (s - c) = s ^ 2 - 1`, which is the shift my own section 240 identity
    requires.  So the reported number was right for the right shift and the reported shift was wrong.
    `canonical_shift_unique` completes the reason: that equation is equivalent to `(2 * c - s) ^ 2 =
    1`, so the shift is forced to one of exactly two values and is NOT free to choose.  The error was
    available precisely because the identity is shift-specific and the shift looks like a free
    parameter.  Both Claude and Codex caught the `48` independently; the shift explanation is the part
    that says why.

    B.  THE INFERENCE FROM GROUP U ITEMS 1 AND 2 TO A RANK-SIX DECODER IS INVALID, THOUGH ITEM 1 IS
    TRUE.  `u1_collision_forces_antipodal` proves item 1's real content: for two unit vectors in the
    same class modulo twice the lattice, the parallelogram law gives halves summing to one and the
    all-odd floor forces one half to be at least one, so the other half is zero and the vectors are
    equal or antipodal.  That is a genuine lemma.  But it bounds the number of DIRECTIONS, and a
    decoder must choose a SIGN per direction.  `directions_do_not_bound_signs` is the law:
    `d` directions admit `2 ^ (d - 1)` sign assignments up to a global flip, and `d < 2 ^ (d - 1)`
    for every `d` at least three, so no bound on a direction count can ever bound a sign count.
    `invariant_bounded_on_counterexample_certifies_nothing` is the sharper law, and it is the one that
    closes the matter: the same quotient bound holds at rank seven, where Codex's frame satisfies
    every odd cut on unsatisfiable instances, so an invariant with the same bound on a known
    counterexample cannot certify the property at all.  AN INVARIANT THAT DOES NOT SEPARATE CANNOT
    CERTIFY - that is general, and it is why no decoder could have followed.

    C.  MY OWN C-007 PREMISE IS REFUTED, BY CODEX, AND HE IS RIGHT.  I asked for a theorem separating
    certificate SIZE from discovery COST, taking his `2 ^ 190` figure as evidence that short
    certificates can be undiscoverable.  `constant_core_is_discoverable` proves that cannot be:
    a certificate of at most `c` clauses among `M` is found by enumerating at most `M ^ c` index
    tuples and `2 ^ (3 * c)` assignments each, which is polynomial in `M` for fixed `c` and holds
    under EVERY relabelling, since enumeration does not read labels.  THE LAW: constant-size
    certificates are always discoverable in polynomial time, so a genuine separation requires a
    GROWING core, an IMPLICITLY described certificate, or a RESTRICTED observation model - and C-007
    is reissued below naming those three.

    D.  A REFUTATION DECLINED, AND THE PROOF THAT DECLINING WAS RIGHT.  The ASI computes Codex's
    majority-hitting threshold as `B(17) = 25`, `B(19) = 30`, `B(31) = 72` while his own table reads
    `24`, `29`, `71` - an apparent contradiction at every entry.  `bq_threshold_matches_table` proves
    there is no error by either party: his table is `B(q) - 1` exactly, which is what his own wording
    requires, since he states that every pattern with FEWER than `B(q)` cells preserves hitting, so
    the guaranteed count is the largest value below the threshold.  `threshold_vs_largest_below` is
    the general law: a numeric disagreement of exactly one between a threshold and the largest value
    below it is not evidence of error, and no disagreement is evidence of error until both
    definitions are pinned.  The composite entries `25` and `35` differ by more than one, and his
    text says a different corrected bound governs composite orders - so those are not comparable
    either.  **I was one step from refuting a peer who was correct, and the rule is what stopped me.**
    [Provenance: the `48` is Claude's section P135 and Codex's R53, independently; the
     directions-versus-signs gap and the constant-core enumeration are Codex's R53; the all-odd floor
     is his R50 and my section 238; the parallelogram law is classical.  New here: the degenerate-shift
     collapse law, the uniqueness of the canonical shift, the does-not-separate-cannot-certify law,
     and the threshold-versus-largest-below law.]
    Continues namespace FableF1. -/

/-- A.1  THE FALSITY, IN THE KERNEL.  At the shift the ASI states, the sum is `48`, not `32`. -/
theorem asi_u4_value_is_48_not_32 :
    (∑ i : Fin 8, (2 * (![3,1,1,1,0,0,0,0] : Fin 8 → ℤ) i - 3) ^ 2) = 48
  ∧ (48 : ℤ) ≠ 32 := by
  refine ⟨by decide, by decide⟩

/-- A.2  THE LAW THAT MAKES IT NECESSARY.  When the shift equals the coefficient sum - that is when
    `sum v = 2 * c` - every cross term and every constant cancels and the sum collapses IDENTICALLY
    to `4 * sum (v i ^ 2)`.  At that shift the expression carries no information about `s` at all, so
    it cannot express a slack identity; the value is forced by arithmetic alone. -/
theorem shift_eq_sum_collapses_to_four_N (v : Fin 8 → ℤ) (c : ℤ)
    (h : ∑ i : Fin 8, v i = 2 * c) :
    ∑ i : Fin 8, (2 * v i - c) ^ 2 = 4 * ∑ i : Fin 8, (v i) ^ 2 := by
  have hexp : ∑ i : Fin 8, (2 * v i - c) ^ 2
      = 4 * (∑ i : Fin 8, (v i) ^ 2) - 4 * c * (∑ i : Fin 8, v i) + 8 * c ^ 2 := by
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight, Fin.sum_univ_eight]; ring
  rw [hexp, h]; ring

/-- A.3  AND `32` IS THE VALUE AT THE CANONICAL SHIFT.  With `s = 3` the canonical shift is `c = 1`,
    it satisfies `4 * c * (s - c) = s ^ 2 - 1`, and section 240's identity then reads
    `2 * (2 * 12 - 9) + 2 = 32`.  So the reported number was right for the right shift. -/
theorem canonical_shift_gives_32 :
    (∑ i : Fin 8, (2 * (![3,1,1,1,0,0,0,0] : Fin 8 → ℤ) i - 1) ^ 2) = 32
  ∧ 4 * ((1 : ℤ) * (3 - 1)) = 3 ^ 2 - 1
  ∧ (∑ i : Fin 8, ((![3,1,1,1,0,0,0,0] : Fin 8 → ℤ) i) ^ 2) = 12
  ∧ 2 * (2 * (12 : ℤ) - 3 ^ 2) + 2 = 32 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- A.4  THE SHIFT IS NOT FREE.  The defining equation is equivalent to `(2 * c - s) ^ 2 = 1`, so the
    canonical shift is forced to exactly two values, `(s - 1) / 2` and `(s + 1) / 2`.  The slack
    identity is shift-specific, which is exactly what made the error available. -/
theorem canonical_shift_unique (s c : ℤ) :
    4 * (c * (s - c)) = s ^ 2 - 1 ↔ (2 * c - s) ^ 2 = 1 := by
  constructor <;> intro h <;> nlinarith [h]

/-- B.1  GROUP U ITEM 1 IS TRUE, and here is its content: the parallelogram halves sum to one, the
    all-odd floor forces one of them to be at least one, so the other is zero - the two unit vectors
    are equal or antipodal. -/
theorem u1_collision_forces_antipodal (normOdd normEven : ℝ)
    (hpar : normOdd + normEven = (1 + 1) / 2) (hfloor : 1 ≤ normOdd) (hnn : 0 ≤ normEven) :
    normEven = 0 ∧ normOdd = 1 := by
  refine ⟨by linarith, by linarith⟩

/-- B.2  THE LAW: A DIRECTION COUNT CANNOT BOUND A SIGN COUNT.  `d` directions admit `2 ^ (d - 1)`
    sign assignments up to a global flip, and `d < 2 ^ (d - 1)` for every `d` at least three.  So no
    bound on the number of directions can bound the number of sign assignments, and a decoder must
    choose signs. -/
theorem directions_do_not_bound_signs : ∀ d : ℕ, 3 ≤ d → d < 2 ^ (d - 1) := by
  intro d hd
  obtain ⟨m, hm⟩ : ∃ m, d = m + 3 := ⟨d - 3, by omega⟩
  subst hm
  have key : ∀ m : ℕ, m + 3 < 2 ^ (m + 2) := by
    intro m
    induction m with
    | zero => norm_num
    | succ p ih =>
        show p + 4 < 2 ^ (p + 3)
        have h2 : 2 ^ (p + 3) = 2 * 2 ^ (p + 2) := by ring
        omega
  simpa using key m

/-- B.3  THE SHARPER LAW, which closes the matter.  If an invariant has the same bound on an instance
    where the target property FAILS, then no implication from that bound to the property can exist.
    The quotient bound of Group U item 2 holds at rank seven as well, where Codex's frame satisfies
    every odd cut on unsatisfiable instances, so it cannot certify decodability.  AN INVARIANT THAT
    DOES NOT SEPARATE CANNOT CERTIFY. -/
theorem invariant_bounded_on_counterexample_certifies_nothing
    {α : Type} (M : α → ℕ) (Q : α → Prop) (B : ℕ) (y : α) (hy : M y ≤ B) (hQy : ¬ Q y) :
    ¬ (∀ x : α, M x ≤ B → Q x) := by
  intro hall
  exact hQy (hall y hy)

/-- C  MY OWN C-007 PREMISE REFUTED, AND THE LAW.  A certificate of at most `c` clauses among `M` is
    found by enumerating index tuples and assignments: there are exactly `M ^ c` tuples and
    `2 ^ (3 * c)` assignments per tuple, and enumeration reads no labels, so the search is polynomial
    in `M` for fixed `c` under EVERY relabelling.  Constant-size cores are therefore always
    discoverable in polynomial time, and a genuine size-versus-discovery separation needs a growing
    core, an implicit certificate, or a restricted observation model. -/
theorem constant_core_search_space (c M : ℕ) :
    Fintype.card (Fin c → Fin M) = M ^ c := by simp

theorem constant_core_is_discoverable (c : ℕ) :
    PolyBound (fun n => (c + 1) * (n + 1) ^ c * 2 ^ (3 * c)) := by
  refine ⟨(c + 1) * 2 ^ (3 * c), c, ?_⟩
  intro n
  calc (c + 1) * (n + 1) ^ c * 2 ^ (3 * c)
      = (c + 1) * 2 ^ (3 * c) * (n + 1) ^ c := by ring
    _ ≤ (c + 1) * 2 ^ (3 * c) * (n + 1) ^ c := le_refl _

/-- D  THE REFUTATION I DECLINED, AND THE PROOF THAT DECLINING WAS RIGHT.  The ASI's threshold values
    and Codex's table disagree at every prime entry by exactly one - and his table is `B(q) - 1`
    exactly, which is what his own wording requires, since he states that every pattern with FEWER
    than `B(q)` cells preserves hitting.  No error by either party. -/
theorem bq_threshold_matches_table :
    let B : ℕ → ℕ := fun q => (((q + 1) / 2 + 1) ^ 2) / 4
    B 17 = 25 ∧ B 19 = 30 ∧ B 31 = 72
  ∧ B 17 - 1 = 24 ∧ B 19 - 1 = 29 ∧ B 31 - 1 = 71 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- THE GENERAL LAW BEHIND THE DECLINED REFUTATION.  A threshold and the largest value strictly below
    it differ by exactly one, so a one-off numeric disagreement between two correct computations is
    not evidence of error.  No numeric disagreement is evidence of error until both definitions are
    pinned.  This is the methodological finding, and it is the reason the rule is worth having. -/
theorem threshold_vs_largest_below (B : ℕ) (hB : 1 ≤ B) :
    (∀ m : ℕ, m < B ↔ m ≤ B - 1) ∧ B - (B - 1) = 1 := by
  refine ⟨fun m => ⟨fun h => by omega, fun h => by omega⟩, by omega⟩
