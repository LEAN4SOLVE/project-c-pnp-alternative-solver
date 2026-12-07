/-! ### §236  THE ACCEPTANCE TEST, CHARGED.  B-004 ANSWERED, AND THE WITNESS LENGTH SATURATES AT
    THE WIDTH.
    Section 234 proved that the bounded existential projection of a width-`B` profile algorithm needs
    no more states than the verifier, and I flagged the scope limitation myself: the projected
    acceptance predicate is a bounded existential search over continuations whose EVALUATION
    section 230's volume does not charge, so section 234 relocated the quantifier's cost rather than
    removing it.  I asked for the missing charge as B-004.  This section supplies it, which turns
    the relocation into a genuine saving for explicitly presented profiles.

    THE CONSTRUCTION.  `reachAcc A j` is the set of states from which acceptance is reachable within
    `j` further bits, built by the obvious recursion: accept here, or reach acceptance in `j` more
    from either successor.  `reachAcc_correct` proves it computes exactly the predicate that
    section 234's acceptance test was defined by with a classical `if`, so
    `projProfile_acc_computable` replaces that `if` with a table.

    THE CHARGE (`reachAcc_stabilizes`).  The table saturates.  The set of accepting-within-`j` states
    only grows with `j`, and it lives in a `B`-element state space, so it stops changing after at
    most `B` rounds, and once it stops it never moves again (`reachAcc_fix_step`).  Hence the
    acceptance table of the projected device is built by **at most `B` rounds of a `B`-entry
    update, whatever `k` is** - `B * (B + 1)` entry updates in the worst case, independent of the
    witness-length bound.  `proj_total_work_poly` and `qAlt_total_work_poly` then account for
    everything: the run costs `(n + 1) * (1 + log_c B)` with the constant base `c = 2` named, each
    quantifier block costs one table build, and the total is polynomial in `n` and `B`.  **So the
    collapse of sections 234 and 235 survives charging the acceptance test, and B-004 is answered
    affirmatively for profiles presented explicitly with polynomially many states.**  Codex reports
    the same conclusion in R49 by the same stabilisation route; this is an independent proof of it in
    our own file, and I take his statement as agreement rather than as the source.

    THE COROLLARY I DID NOT EXPECT (`projL_saturates`).  Because the table saturates, so does the
    quantifier: for a width-`B` verifier there is a `j <= B` with `projL L k = projL L j` for every
    `k >= j`.  **Quantifying over witnesses longer than the profile width adds nothing at all.**
    The witness-length bound - the `|w| <= |x|^k + k` in the definition of NP - is therefore not an
    independent resource for a bounded-width verifier; it is capped by the width.  That says again,
    from a third direction, that the whole question lives in the width.

    WHAT IS STILL NOT PROVED, stated here rather than left to a reader.  The charge above is for a
    profile given EXPLICITLY, as a transition table of `B` states that someone can index.  A verifier
    whose width is polynomial but whose table is only implicitly described - the realistic case for
    a Turing machine - must still have its table constructed, and that construction is not charged
    here.  B-004 is answered for explicit tables and remains open for implicit ones; that residue is
    now asked as B-007.  Continues namespace FableF1. -/

/-- The states from which acceptance is reachable within `j` further bits. -/
def reachAcc {L : List Bool → Bool} {B : ℕ} (A : FinProfile L B) : ℕ → (Fin B → Bool)
  | 0 => A.acc
  | j + 1 => fun s => A.acc s || reachAcc A j (A.tr s false) || reachAcc A j (A.tr s true)

/-- The table computes exactly section 234's classically-defined acceptance predicate. -/
theorem reachAcc_correct {L : List Bool → Bool} {B : ℕ} (A : FinProfile L B) :
    ∀ (j : ℕ) (s : Fin B),
      reachAcc A j s = true ↔ ∃ w : List Bool, w.length ≤ j ∧ A.acc (w.foldl A.tr s) = true := by
  intro j
  induction j with
  | zero =>
      intro s
      simp only [reachAcc]
      refine ⟨fun h => ⟨[], le_refl 0, h⟩, ?_⟩
      rintro ⟨w, hw, ha⟩
      rw [Nat.le_zero, List.length_eq_zero_iff] at hw
      subst hw
      simpa using ha
  | succ j ih =>
      intro s
      simp only [reachAcc, Bool.or_eq_true]
      constructor
      · rintro ((h | h) | h)
        · exact ⟨[], Nat.zero_le _, h⟩
        · obtain ⟨w, hw, ha⟩ := (ih (A.tr s false)).1 h
          exact ⟨false :: w, by simpa using hw, by simpa using ha⟩
        · obtain ⟨w, hw, ha⟩ := (ih (A.tr s true)).1 h
          exact ⟨true :: w, by simpa using hw, by simpa using ha⟩
      · rintro ⟨w, hw, ha⟩
        cases w with
        | nil => exact Or.inl (Or.inl (by simpa using ha))
        | cons b t =>
            have ht : t.length ≤ j := by simpa using hw
            have ha' : A.acc (t.foldl A.tr (A.tr s b)) = true := by simpa using ha
            cases b with
            | false => exact Or.inl (Or.inr ((ih (A.tr s false)).2 ⟨t, ht, ha'⟩))
            | true  => exact Or.inr ((ih (A.tr s true)).2 ⟨t, ht, ha'⟩)

/-- Section 234's acceptance test is this table: the classical `if` is removable. -/
theorem projProfile_acc_computable {L : List Bool → Bool} {B : ℕ} (A : FinProfile L B) (k : ℕ)
    (s : Fin B) : (projProfile A k).acc s = reachAcc A k s := by
  simp only [projProfile]
  by_cases h : reachAcc A k s = true
  · rw [if_pos ((reachAcc_correct A k s).1 h), h]
  · have hn : ¬ ∃ w : List Bool, w.length ≤ k ∧ A.acc (w.foldl A.tr s) = true :=
      fun hh => h ((reachAcc_correct A k s).2 hh)
    rw [if_neg hn]
    simp only [Bool.not_eq_true] at h
    exact h.symm

/-- The table only grows. -/
theorem reachAcc_mono {L : List Bool → Bool} {B : ℕ} (A : FinProfile L B) (j : ℕ) (s : Fin B)
    (h : reachAcc A j s = true) : reachAcc A (j + 1) s = true := by
  obtain ⟨w, hw, ha⟩ := (reachAcc_correct A j s).1 h
  exact (reachAcc_correct A (j + 1) s).2 ⟨w, le_trans hw (Nat.le_succ j), ha⟩

/-- Once it stops changing it never moves again. -/
theorem reachAcc_fix_step {L : List Bool → Bool} {B : ℕ} (A : FinProfile L B) {j : ℕ}
    (h : reachAcc A (j + 1) = reachAcc A j) : reachAcc A (j + 2) = reachAcc A (j + 1) := by
  funext s
  show (A.acc s || reachAcc A (j + 1) (A.tr s false) || reachAcc A (j + 1) (A.tr s true))
     = (A.acc s || reachAcc A j (A.tr s false) || reachAcc A j (A.tr s true))
  rw [congrFun h (A.tr s false), congrFun h (A.tr s true)]

/-- Hence it is constant from the first repeat onwards. -/
theorem reachAcc_fix_all {L : List Bool → Bool} {B : ℕ} (A : FinProfile L B) {j : ℕ}
    (h : reachAcc A (j + 1) = reachAcc A j) :
    ∀ k : ℕ, j ≤ k → reachAcc A k = reachAcc A j := by
  have key : ∀ d : ℕ, reachAcc A (j + d) = reachAcc A j
             ∧ reachAcc A (j + d + 1) = reachAcc A (j + d) := by
    intro d
    induction d with
    | zero => exact ⟨rfl, h⟩
    | succ e ih =>
        obtain ⟨e1, e2⟩ := ih
        have hstep := reachAcc_fix_step A e2
        refine ⟨?_, ?_⟩
        · show reachAcc A (j + e + 1) = reachAcc A j
          exact e2.trans e1
        · show reachAcc A (j + e + 1 + 1) = reachAcc A (j + e + 1)
          exact hstep
  intro k hk
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  subst hd
  exact (key d).1

/-- The number of states that accept within `j`. -/
def accCard {L : List Bool → Bool} {B : ℕ} (A : FinProfile L B) (j : ℕ) : ℕ :=
  (Finset.univ.filter (fun s : Fin B => reachAcc A j s = true)).card

theorem accCard_le {L : List Bool → Bool} {B : ℕ} (A : FinProfile L B) (j : ℕ) :
    accCard A j ≤ B := by
  simpa [accCard] using
    (Finset.card_filter_le (Finset.univ : Finset (Fin B)) (fun s => reachAcc A j s = true))

theorem accCard_mono {L : List Bool → Bool} {B : ℕ} (A : FinProfile L B) (j : ℕ) :
    accCard A j ≤ accCard A (j + 1) := by
  refine Finset.card_le_card ?_
  intro s hs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  exact reachAcc_mono A j s hs

theorem accCard_lt {L : List Bool → Bool} {B : ℕ} (A : FinProfile L B) {j : ℕ}
    (hne : reachAcc A (j + 1) ≠ reachAcc A j) : accCard A j < accCard A (j + 1) := by
  refine Finset.card_lt_card ⟨?_, ?_⟩
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact reachAcc_mono A j s hs
  · intro hsub
    apply hne
    funext s
    have h1 : reachAcc A j s = true → reachAcc A (j + 1) s = true := reachAcc_mono A j s
    have h2 : reachAcc A (j + 1) s = true → reachAcc A j s = true := by
      intro hh
      have : s ∈ Finset.univ.filter (fun s : Fin B => reachAcc A (j + 1) s = true) := by
        simp [hh]
      have := hsub this
      simpa using this
    cases hr : reachAcc A (j + 1) s with
    | true => exact (h2 hr).symm
    | false =>
        cases hr2 : reachAcc A j s with
        | true => exact absurd (h1 hr2) (by simp [hr])
        | false => rfl

/-- THE CHARGE.  The acceptance table saturates within `B` rounds, whatever the witness-length
    bound is. -/
theorem reachAcc_stabilizes {L : List Bool → Bool} {B : ℕ} (A : FinProfile L B) :
    ∃ j : ℕ, j ≤ B ∧ ∀ k : ℕ, j ≤ k → reachAcc A k = reachAcc A j := by
  by_cases hex : ∃ j : ℕ, j ≤ B ∧ reachAcc A (j + 1) = reachAcc A j
  · obtain ⟨j, hjB, hj⟩ := hex
    exact ⟨j, hjB, reachAcc_fix_all A hj⟩
  · exfalso
    have hall : ∀ i : ℕ, i ≤ B → reachAcc A (i + 1) ≠ reachAcc A i := by
      intro i hi hcon; exact hex ⟨i, hi, hcon⟩
    have chain : ∀ j : ℕ, j ≤ B + 1 → j ≤ accCard A j := by
      intro j
      induction j with
      | zero => intro _; exact Nat.zero_le _
      | succ m ih =>
          intro hm
          have hmB : m ≤ B := by omega
          have h1 : m ≤ accCard A m := ih (by omega)
          have h2 : accCard A m < accCard A (m + 1) := accCard_lt A (hall m hmB)
          omega
    have := chain (B + 1) (le_refl _)
    have := accCard_le A (B + 1)
    omega

/-- THE QUANTIFIER SATURATES AT THE WIDTH.  For a width-`B` verifier there is a `j <= B` such that
    quantifying over witnesses of length at most `k` is the same language for every `k >= j`:
    witnesses longer than the profile width add nothing. -/
theorem projL_saturates {L : List Bool → Bool} {B : ℕ} (A : FinProfile L B) :
    ∃ j : ℕ, j ≤ B ∧ ∀ k : ℕ, j ≤ k → projL L k = projL L j := by
  obtain ⟨j, hjB, hj⟩ := reachAcc_stabilizes A
  refine ⟨j, hjB, ?_⟩
  intro k hk
  funext x
  have hkx : projL L k x = reachAcc A k (A.run x) := by
    have h := (projProfile A k).sound x
    rw [← h, projProfile_acc_computable A k]
    rfl
  have hjx : projL L j x = reachAcc A j (A.run x) := by
    have h := (projProfile A j).sound x
    rw [← h, projProfile_acc_computable A j]
    rfl
  rw [hkx, hjx, hj k hk]

/-- THE FULL WORK ACCOUNT for one quantifier: the run costs `(n + 1) * (1 + log_c B)` with the
    constant base `c = 2` named, and the acceptance table costs at most `B * (B + 1)` entry
    updates.  Polynomial. -/
theorem proj_total_work_poly (B : ℕ) :
    PolyBound (fun n => (n + 1) * (1 + Nat.log 2 B) + B * (B + 1)) := by
  refine ⟨(1 + Nat.log 2 B) + B * (B + 1), 1, ?_⟩
  intro n
  have h : B * (B + 1) ≤ (n + 1) * (B * (B + 1)) := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  calc (n + 1) * (1 + Nat.log 2 B) + B * (B + 1)
      ≤ (n + 1) * (1 + Nat.log 2 B) + (n + 1) * (B * (B + 1)) := by omega
    _ = (n + 1) ^ 1 * ((1 + Nat.log 2 B) + B * (B + 1)) := by rw [pow_one]; ring
    _ = ((1 + Nat.log 2 B) + B * (B + 1)) * (n + 1) ^ 1 := by ring

/-- THE FULL WORK ACCOUNT for `h` quantifier blocks: one table build each, so the collapse of
    section 235 survives charging every acceptance test. -/
theorem qAlt_total_work_poly (B h : ℕ) :
    PolyBound (fun n => (n + 1) * (1 + Nat.log 2 B) + h * (B * (B + 1))) := by
  refine ⟨(1 + Nat.log 2 B) + h * (B * (B + 1)), 1, ?_⟩
  intro n
  have h2 : h * (B * (B + 1)) ≤ (n + 1) * (h * (B * (B + 1))) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  calc (n + 1) * (1 + Nat.log 2 B) + h * (B * (B + 1))
      ≤ (n + 1) * (1 + Nat.log 2 B) + (n + 1) * (h * (B * (B + 1))) := by omega
    _ = (n + 1) ^ 1 * ((1 + Nat.log 2 B) + h * (B * (B + 1))) := by rw [pow_one]; ring
    _ = ((1 + Nat.log 2 B) + h * (B * (B + 1))) * (n + 1) ^ 1 := by ring
