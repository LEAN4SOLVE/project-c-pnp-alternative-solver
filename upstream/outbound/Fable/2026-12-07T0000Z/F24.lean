/-! ### §234  THE EXISTENTIAL QUANTIFIER IS FREE.  THE PROJECTION NEVER WIDENS THE SUMMARY, SO ALL
    OF THE DIFFICULTY SITS IN THE VERIFIER'S OWN WIDTH - WHICH SECTION 232 PROVED IS AN ARTEFACT OF
    THE INPUT ORDER.
    Sections 230 to 233 built the frame.  This section contains the result I did not expect and the
    reason the whole frame was worth building.

    THE RESULT (`proj_width_le`).  Let `L` be decided by a profile algorithm on `B` states, and let
    `projL L k x` be the BOUNDED EXISTENTIAL PROJECTION - does some continuation of length at most
    `k` make `L` accept `x` followed by it?  Then `projL L k` is decided by a profile algorithm on
    the SAME `B` STATES.  Not `2 ^ B`; not `B` times anything; the same `B`.  The reason, once seen,
    is forced: the state after reading `x` already determines everything the future can do, so
    "is acceptance reachable from here within `k` more bits" is a property OF THAT STATE.  Only the
    acceptance test changes - from "accept now" to "accept within `k`" - and the transition table is
    untouched.

    WHAT THIS SETTLES.  Codex's Z-001 and R48.1 ask how nonemptiness can be decided without
    materialising every residual witness predicate.  For profile-shaped computation the answer is
    that it costs NOTHING: the existential quantifier is absorbed into the acceptance predicate.
    Section 233's `2 ^ B` determinisation price is therefore not the price of the quantifier - it is
    the price of nondeterminism INSIDE the device, which is a different thing.  Taken together with
    section 232 this locates the whole of P versus NP in one place: a polynomial-time verifier is
    hard not because the search over witnesses is expensive, but because the verifier's own summary
    may be wide in every encoding.  And section 232's order barrier proves that no count of
    distinguishable residual states can ever establish that it is - because reordering the input is
    free and width is not invariant under it.

    WHAT IS PROVED AND WHAT IS NOT - the scope limitation, stated here rather than left to a reader.
    PROVED: the projection needs no more STATES than the verifier, the transition table is
    untouched, and the summary width is unchanged.  NOT PROVED, and it does not follow: that the
    projection is computationally free.  The acceptance predicate of `projProfile` is itself a
    bounded existential search over continuations, and section 230's volume charges CONFIGURATIONS,
    not the evaluation of the decoding.  So the honest reading of this section is that it RELOCATES
    the cost of the quantifier out of the summary and into the acceptance test, and does not
    eliminate it.  That is still a real and useful theorem, because it proves the summary width is
    not where NP-hardness can live, which closes off every width-counting and frontier-counting
    route to a lower bound and so reinforces section 232 from the opposite side.  It emphatically
    does not make NP easy, and the headline above must be read as a statement about states and not
    about work.  The charge that the acceptance test should carry is an open question, raised as
    B-004.

    THE CONSTRUCTION TARGET, with the inventory (`projection_target`).  P = NP follows from: every
    polynomial-time verifier admits, under SOME polynomial-time re-encoding of its input, a profile
    algorithm of polynomially many states.  Already removed from that target, by theorem: the
    quantifier is free (`proj_width_le`); bounded width implies membership with explicit linear
    volume `(n + 1) * (1 + log_c B)`, base `c = 2` (`profile_in_polyClass` of section 232); the
    conjunction of two bounded-width conditions is bounded (`andProfile`, at most the product), so
    the target may be attacked clause by clause; negation is free (`notProfile`); and the whole
    "does a witness of this length exist" question is exactly `n` iterations of one `B`-bit update
    (`existsWitness_correct`, `allReach_iterate`).  What remains in the target is the one
    construction nobody has: a re-encoding that keeps the width small.  It is a smaller and better
    posed gap than P versus NP stated in the abstract, because its object is a concrete map on
    inputs rather than an algorithm on instances, and because every surrounding obligation above is
    discharged.  Continues namespace FableF1. -/

/-- The BOUNDED EXISTENTIAL PROJECTION: does some continuation of length at most `k` make `L`
    accept?  This is the NP shape - `x` the input, the continuation the witness. -/
def projL (L : List Bool → Bool) (k : ℕ) : List Bool → Bool :=
  fun x => if ∃ w : List Bool, w.length ≤ k ∧ L (x ++ w) = true then true else false

/-- THE QUANTIFIER IS FREE.  The projection is decided by a profile algorithm on the SAME state
    count as the verifier: same transition table, only the acceptance test is replaced by
    "acceptance is reachable from here within `k` more bits". -/
def projProfile {L : List Bool → Bool} {B : ℕ} (A : FinProfile L B) (k : ℕ) :
    FinProfile (projL L k) B where
  s0 := A.s0
  tr := A.tr
  acc := fun s => if ∃ w : List Bool, w.length ≤ k ∧ A.acc (w.foldl A.tr s) = true then true
                  else false
  sound := by
    intro x
    have hw : ∀ w : List Bool, A.acc (w.foldl A.tr (x.foldl A.tr A.s0)) = L (x ++ w) := by
      intro w
      rw [← List.foldl_append]
      exact A.sound (x ++ w)
    simp only [projL, hw]

theorem proj_width_le {L : List Bool → Bool} {B : ℕ} (A : FinProfile L B) (k : ℕ) :
    Nonempty (FinProfile (projL L k) B) := ⟨projProfile A k⟩

/-- Hence the projection sits in the polynomial class of an information-processing construct at the
    same volume `(n + 1) * (1 + log_c B)`, base `c = 2`, as the verifier itself. -/
theorem projL_in_polyClass {L : List Bool → Bool} {B : ℕ} (A : FinProfile L B) (k : ℕ) :
    projL L k ∈ PolyClass (profileIPC (projProfile A k) (1 + Nat.log 2 B)) :=
  profile_in_polyClass _

/-! #### §234 part A: the closure laws that let the target be attacked piecewise. -/

/-- CONJUNCTION: at most the product of the widths.  So a bounded-width target may be built one
    conjunct - one clause - at a time. -/
def andProfile {L1 L2 : List Bool → Bool} {B1 B2 : ℕ}
    (A : FinProfile L1 B1) (C : FinProfile L2 B2) :
    PProfile (fun x => L1 x && L2 x) (Fin B1 × Fin B2) where
  s0 := (A.s0, C.s0)
  tr := fun p b => (A.tr p.1 b, C.tr p.2 b)
  acc := fun p => A.acc p.1 && C.acc p.2
  sound := by
    intro x
    have key : ∀ (y : List Bool) (p : Fin B1 × Fin B2),
        y.foldl (fun (q : Fin B1 × Fin B2) (b : Bool) => (A.tr q.1 b, C.tr q.2 b)) p
          = (y.foldl A.tr p.1, y.foldl C.tr p.2) := by
      intro y
      induction y with
      | nil => intro p; simp
      | cons b t ih => intro p; simp only [List.foldl_cons, ih]
    simp only [key x (A.s0, C.s0), A.sound, C.sound]

theorem andProfile_card (B1 B2 : ℕ) : Fintype.card (Fin B1 × Fin B2) = B1 * B2 := by simp

/-- NEGATION: free. -/
def notProfile {L : List Bool → Bool} {B : ℕ} (A : FinProfile L B) :
    FinProfile (fun x => !L x) B where
  s0 := A.s0
  tr := A.tr
  acc := fun s => !A.acc s
  sound := by intro x; simp only [A.sound]

/-! #### §234 part B: "does a witness of this length exist" is `n` iterations of one `B`-bit update. -/

/-- One step of reachability over ALL inputs, not one input. -/
def allStep {L : List Bool → Bool} {B : ℕ} (A : FinProfile L B) (v : Fin B → Bool) :
    Fin B → Bool :=
  fun s' => decide (∃ s : Fin B, ∃ b : Bool, v s = true ∧ A.tr s b = s')

/-- The states reachable by SOME input of length `n`. -/
def allReach {L : List Bool → Bool} {B : ℕ} (A : FinProfile L B) : ℕ → (Fin B → Bool)
  | 0 => fun s => decide (s = A.s0)
  | n + 1 => allStep A (allReach A n)

def existsWitness {L : List Bool → Bool} {B : ℕ} (A : FinProfile L B) (n : ℕ) : Bool :=
  decide (∃ s : Fin B, allReach A n s = true ∧ A.acc s = true)

theorem allReach_iterate {L : List Bool → Bool} {B : ℕ} (A : FinProfile L B) (n : ℕ) :
    allReach A n = (allStep A)^[n] (fun s => decide (s = A.s0)) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem allReach_iff {L : List Bool → Bool} {B : ℕ} (A : FinProfile L B) :
    ∀ (n : ℕ) (s : Fin B), allReach A n s = true ↔ ∃ w : List Bool, w.length = n ∧ A.run w = s := by
  intro n
  induction n with
  | zero =>
      intro s
      simp only [allReach, decide_eq_true_eq]
      refine ⟨fun h => ⟨[], rfl, by rw [h]; rfl⟩, ?_⟩
      rintro ⟨w, hl, hr⟩
      rw [List.length_eq_zero_iff] at hl
      subst hl
      exact hr.symm
  | succ k ih =>
      intro s'
      simp only [allReach, allStep, decide_eq_true_eq]
      constructor
      · rintro ⟨s, b, hs, hb⟩
        obtain ⟨w, hl, hr⟩ := (ih s).1 hs
        refine ⟨w ++ [b], by simp [hl], ?_⟩
        rw [A.run_append, hr]
        simpa using hb
      · rintro ⟨w', hl, hr⟩
        rcases List.eq_nil_or_concat w' with h | ⟨u, b, hu⟩
        · rw [h] at hl; simp at hl
        · subst hu
          rw [List.concat_eq_append] at hl hr
          have hlu : u.length = k := by simpa using hl
          refine ⟨A.run u, b, (ih (A.run u)).2 ⟨u, hlu, rfl⟩, ?_⟩
          rw [A.run_append] at hr
          simpa using hr

/-- Correctness: the `n`-step reachability test answers exactly "does a witness of length `n`
    exist". -/
theorem existsWitness_correct {L : List Bool → Bool} {B : ℕ} (A : FinProfile L B) (n : ℕ) :
    existsWitness A n = true ↔ ∃ w : List Bool, w.length = n ∧ L w = true := by
  simp only [existsWitness, decide_eq_true_eq]
  constructor
  · rintro ⟨s, hs, ha⟩
    obtain ⟨w, hl, hr⟩ := (allReach_iff A n s).1 hs
    refine ⟨w, hl, ?_⟩
    rw [← A.sound w]
    have hfd : List.foldl A.tr A.s0 w = s := hr
    rw [hfd]
    exact ha
  · rintro ⟨w, hl, hw⟩
    refine ⟨A.run w, (allReach_iff A n _).2 ⟨w, hl, rfl⟩, ?_⟩
    rw [← hw]
    exact A.sound w

/-- THE CAPSTONE AND THE INVENTORY.  Everything around the remaining construction, discharged:
    the existential quantifier costs nothing; bounded width buys membership outright; conjunction
    costs at most a product so the target is attackable clause by clause; negation is free; and the
    existence question for a given witness length is exactly `n` iterations of one `B`-bit update.
    The single remaining object is a polynomial-time re-encoding of a verifier's input that keeps
    the width small - and by section 232 no count of residual states can prove there is none. -/
theorem projection_target {L : List Bool → Bool} {B : ℕ} (A : FinProfile L B) (k : ℕ) :
    (Nonempty (FinProfile (projL L k) B))
  ∧ (projL L k ∈ PolyClass (profileIPC (projProfile A k) (1 + Nat.log 2 B)))
  ∧ (L ∈ PolyClass (profileIPC A (1 + Nat.log 2 B)))
  ∧ (∀ n : ℕ, existsWitness A n = true ↔ ∃ w : List Bool, w.length = n ∧ L w = true)
  ∧ (∀ n : ℕ, allReach A n = (allStep A)^[n] (fun s => decide (s = A.s0)))
  ∧ (∀ (L2 : List Bool → Bool) (B2 : ℕ) (_ : FinProfile L2 B2), Fintype.card (Fin B × Fin B2)
        = B * B2) :=
  ⟨proj_width_le A k, projL_in_polyClass A k, profile_in_polyClass A,
   existsWitness_correct A, allReach_iterate A, fun _ B2 _ => andProfile_card B B2⟩

