/-! ### §233  EXISTENTIAL COMPRESSION: THE EXACT CONDITION UNDER WHICH A SEARCH COLLAPSES TO A
    SINGLE PATH, AND THE EXACT PRICE WHEN IT DOES NOT.
    Codex's Z-001 and R48.1 name existential compression the highest-priority open question: decide
    whether an accepting witness EXISTS without materialising every distinct residual witness
    predicate.  Section 232 supplied the frame - a profile algorithm is any once-through device
    carrying a bounded summary - and proved that its state count is exactly the number of distinct
    prefix behaviours.  This section settles the nondeterministic case, which is the case NP is made
    of, and gives both bounds.

    THE OBJECT.  An `NProfile B` is a nondeterministic once-through device on `B` states: reading a
    bit from `s` may move to any state in the list `N.tr s b`.  `N.best s sigma` is the existential
    semantics - SOME run from `s` on `sigma` ends accepting - and `N.lang` is the language.  This is
    the bounded existential projection in its purest form: the witness bits are the
    nondeterministic choices, and the question is whether the existential quantifier can be run
    forward within a bounded summary.

    THE UPPER BOUND, ALWAYS (`nprofile_reach_profile`).  The forward reachable SET is a compositional
    summary, and acceptance of the language is decided by it (`reach_accept`).  So every
    nondeterministic profile on `B` states determinises to a deterministic profile on `2 ^ B` states,
    and by section 232 that is an information-processing construct with volume
    `(n + 1) * (1 + log_c (2 ^ B))`, base `c = 2`.  Exponential in `B`, polynomial in `n`.

    THE COLLAPSE, EXACTLY (`greedyFinProfile`, `greedy_in_polyClass`).  Call `dmn s b` a DOMINATING
    successor when it is itself a legal successor and it accepts whenever ANY successor does.  If
    every choice has one, the existential search collapses to a single deterministic path: `B`
    states, no powerset, volume `(n + 1) * (1 + log_c B)`.  That is existential compression, with
    the condition stated and the algorithm exhibited.  `dominates_of_selection` proves the condition
    is not merely sufficient but FORCED: any selection from the nondeterministic choices that yields
    a correct deterministic device is a dominating successor.  So the question "can this search be
    compressed to a single path?" is EXACTLY the question "does a dominating successor exist?", and
    the gap between `B` and `2 ^ B` is precisely its absence.  Nothing in between is possible for
    a selection-shaped device.

    WHAT THIS DOES AND DOES NOT DELIVER.  It converts Z-001 from a search for a representation into
    a search for a domination order on one concrete transition structure, which is a finite,
    checkable object per construction rather than an open-ended invention.  It does not decide
    NAE-SAT: for that one must exhibit a dominating successor for the NAE transition structure, or
    prove none exists, and section 232's order barrier shows that a proof that none exists cannot
    come from counting residual states.  Continues namespace FableF1. -/

/-- A profile algorithm over an arbitrary state type, generalising section 232's `FinProfile`. -/
structure PProfile (L : List Bool → Bool) (S : Type) where
  s0 : S
  tr : S → Bool → S
  acc : S → Bool
  sound : ∀ x : List Bool, acc (x.foldl tr s0) = L x

namespace PProfile

variable {L : List Bool → Bool} {S : Type}

def run (A : PProfile L S) (ρ : List Bool) : S := ρ.foldl A.tr A.s0

theorem run_append (A : PProfile L S) (ρ τ : List Bool) :
    A.run (ρ ++ τ) = τ.foldl A.tr (A.run ρ) := by
  simp [run, List.foldl_append]

theorem behav_of_run (A : PProfile L S) {ρ ρ' : List Bool} (h : A.run ρ = A.run ρ') :
    behav L ρ = behav L ρ' := by
  funext σ
  have h1 : L (ρ ++ σ) = A.acc (σ.foldl A.tr (A.run ρ)) := by
    rw [← A.run_append]; exact (A.sound _).symm
  have h2 : L (ρ' ++ σ) = A.acc (σ.foldl A.tr (A.run ρ')) := by
    rw [← A.run_append]; exact (A.sound _).symm
  simp only [behav, h1, h2, h]

/-- The profile barrier over an arbitrary finite state type. -/
theorem card_le (A : PProfile L S) [Fintype S] {α : Type} [Fintype α] (g : α → List Bool)
    (hg : Function.Injective fun a => behav L (g a)) : Fintype.card α ≤ Fintype.card S :=
  Fintype.card_le_of_injective _ (fun _a _a' h => hg (A.behav_of_run h))

/-- Every finite-state profile becomes a `Fin`-indexed one, so section 232's construct applies. -/
def toFinProfile (A : PProfile L S) [Fintype S] : FinProfile L (Fintype.card S) := by
  classical
  refine { s0 := (Fintype.equivFin S) A.s0,
           tr := fun u b => (Fintype.equivFin S) (A.tr ((Fintype.equivFin S).symm u) b),
           acc := fun u => A.acc ((Fintype.equivFin S).symm u),
           sound := ?_ }
  have key : ∀ (x : List Bool) (s : S),
      x.foldl (fun u b => (Fintype.equivFin S) (A.tr ((Fintype.equivFin S).symm u) b))
        ((Fintype.equivFin S) s) = (Fintype.equivFin S) (x.foldl A.tr s) := by
    intro x
    induction x with
    | nil => intro s; simp
    | cons b t ih => intro s; simp only [List.foldl_cons, Equiv.symm_apply_apply, ih]
  intro x
  rw [key x A.s0, Equiv.symm_apply_apply]
  exact A.sound x

end PProfile

/-- The general summary criterion over an arbitrary state type. -/
def pProfile_of_summary {L : List Bool → Bool} {S : Type}
    (sum : List Bool → S) (step : S → Bool → S) (hstep : ∀ ρ b, sum (ρ ++ [b]) = step (sum ρ) b)
    (dec : S → Bool) (hdec : ∀ x, dec (sum x) = L x) : PProfile L S where
  s0 := sum []
  tr := step
  acc := dec
  sound := by
    intro x
    have key : ∀ (y ρ : List Bool), y.foldl step (sum ρ) = sum (ρ ++ y) := by
      intro y
      induction y with
      | nil => intro ρ; simp
      | cons b t ih => intro ρ; rw [List.foldl_cons, ← hstep ρ b, ih (ρ ++ [b])]; simp
    have h := key x []
    simp only [List.nil_append] at h
    rw [h, hdec]

/-! #### §233 part A: the nondeterministic object and its existential semantics. -/

/-- A NONDETERMINISTIC once-through device on `B` states.  Reading `b` from `s` may move to any
    state of `N.tr s b`; the witness bits ARE the nondeterministic choices. -/
structure NProfile (B : ℕ) where
  s0 : Fin B
  tr : Fin B → Bool → List (Fin B)
  acc : Fin B → Bool

namespace NProfile

variable {B : ℕ}

/-- Existential semantics: SOME run from `s` on `σ` ends accepting. -/
def best (N : NProfile B) : Fin B → List Bool → Bool
  | s, []     => N.acc s
  | s, b :: t => (N.tr s b).any (fun s' => N.best s' t)

def lang (N : NProfile B) : List Bool → Bool := fun x => N.best N.s0 x

theorem best_nil (N : NProfile B) (s : Fin B) : N.best s [] = N.acc s := rfl

theorem best_cons (N : NProfile B) (s : Fin B) (b : Bool) (t : List Bool) :
    N.best s (b :: t) = (N.tr s b).any (fun s' => N.best s' t) := rfl

/-- One step of forward reachability, as a Boolean vector over the states. -/
def rstep (N : NProfile B) (v : Fin B → Bool) (b : Bool) : Fin B → Bool :=
  fun s' => decide (∃ s, v s = true ∧ s' ∈ N.tr s b)

/-- The forward reachable set after reading `ρ`. -/
def reach (N : NProfile B) (ρ : List Bool) : Fin B → Bool :=
  ρ.foldl N.rstep (fun s => decide (s = N.s0))

theorem reach_step (N : NProfile B) (ρ : List Bool) (b : Bool) :
    N.reach (ρ ++ [b]) = N.rstep (N.reach ρ) b := by
  simp [reach, List.foldl_append]

/-- THE TRANSFER LEMMA.  Pushing the reachable set forward and then asking for an accepting state
    is the same as asking the existential semantics from the current set.  This is what makes the
    reachable set a sound summary of an existential search. -/
theorem reach_accept (N : NProfile B) :
    ∀ (x : List Bool) (v : Fin B → Bool),
      (∃ s, (x.foldl N.rstep v) s = true ∧ N.acc s = true)
        ↔ (∃ s, v s = true ∧ N.best s x = true) := by
  intro x
  induction x with
  | nil => intro v; simp [best_nil]
  | cons b t ih =>
      intro v
      rw [List.foldl_cons, ih (N.rstep v b)]
      constructor
      · rintro ⟨s', hs', hb⟩
        simp only [rstep, decide_eq_true_eq] at hs'
        obtain ⟨s, hv, hmem⟩ := hs'
        refine ⟨s, hv, ?_⟩
        rw [best_cons]
        exact List.any_eq_true.2 ⟨s', hmem, hb⟩
      · rintro ⟨s, hv, hb⟩
        rw [best_cons] at hb
        obtain ⟨s', hmem, hb'⟩ := List.any_eq_true.1 hb
        refine ⟨s', ?_, hb'⟩
        simp only [rstep, decide_eq_true_eq]
        exact ⟨s, hv, hmem⟩

/-- THE UNIVERSAL UPPER BOUND: determinisation.  Every nondeterministic profile on `B` states has a
    deterministic profile whose state type is the `2 ^ B` Boolean vectors. -/
def reachProfile (N : NProfile B) : PProfile N.lang (Fin B → Bool) :=
  pProfile_of_summary N.reach N.rstep (N.reach_step)
    (fun v => decide (∃ s, v s = true ∧ N.acc s = true))
    (by
      intro x
      have h := N.reach_accept x (fun s => decide (s = N.s0))
      have hr : N.reach x = x.foldl N.rstep (fun s => decide (s = N.s0)) := rfl
      have h2 : (∃ s, N.reach x s = true ∧ N.acc s = true) ↔ N.lang x = true := by
        rw [hr, h]
        refine ⟨?_, fun hb => ⟨N.s0, by simp, hb⟩⟩
        rintro ⟨s, hs, hb⟩
        simp only [decide_eq_true_eq] at hs
        subst hs
        exact hb
      refine Bool.eq_iff_iff.2 ?_
      rw [decide_eq_true_eq]
      exact h2)

theorem reachProfile_card : Fintype.card (Fin B → Bool) = 2 ^ B := by simp

/-! #### §233 part B: the collapse, and the proof that its condition is forced. -/

/-- `dmn s b` DOMINATES the choices at `(s, b)`: it is itself a legal successor, and it accepts
    whenever any successor does. -/
def Dominating (N : NProfile B) (dmn : Fin B → Bool → Fin B) : Prop :=
  (∀ s b, dmn s b ∈ N.tr s b)
  ∧ (∀ s b σ, ((N.tr s b).any fun s' => N.best s' σ) = true → N.best (dmn s b) σ = true)

theorem greedy_run (N : NProfile B) {dmn : Fin B → Bool → Fin B} (h : N.Dominating dmn) :
    ∀ (x : List Bool) (s : Fin B), N.acc (x.foldl dmn s) = N.best s x := by
  intro x
  induction x with
  | nil => intro s; simp [best_nil]
  | cons b t ih =>
      intro s
      rw [List.foldl_cons, ih (dmn s b), best_cons]
      refine Bool.eq_iff_iff.2 ⟨fun hb => ?_, fun hb => ?_⟩
      · exact List.any_eq_true.2 ⟨dmn s b, h.1 s b, hb⟩
      · exact h.2 s b t hb

/-- THE COLLAPSE.  A dominating successor turns the existential search into a single deterministic
    path on the SAME `B` states: no powerset, no witness enumeration. -/
def greedyFinProfile (N : NProfile B) {dmn : Fin B → Bool → Fin B} (h : N.Dominating dmn) :
    FinProfile N.lang B where
  s0 := N.s0
  tr := dmn
  acc := N.acc
  sound := fun x => N.greedy_run h x N.s0

/-- THE CONDITION IS FORCED.  Any selection from the nondeterministic choices that yields a correct
    deterministic device IS a dominating successor.  So compressibility to a single path and the
    existence of a dominating successor are the same property. -/
theorem dominates_of_selection (N : NProfile B) (sel : Fin B → Bool → Fin B)
    (hmem : ∀ s b, sel s b ∈ N.tr s b)
    (hcorrect : ∀ (x : List Bool) (s : Fin B), N.acc (x.foldl sel s) = N.best s x) :
    N.Dominating sel := by
  refine ⟨hmem, ?_⟩
  intro s b σ hany
  have h1 : N.acc ((b :: σ).foldl sel s) = N.best s (b :: σ) := hcorrect (b :: σ) s
  rw [best_cons] at h1
  rw [List.foldl_cons] at h1
  rw [hcorrect σ (sel s b)] at h1
  rw [h1]
  exact hany

end NProfile

/-- EXISTENTIAL COMPRESSION, DELIVERED.  Given a dominating successor, the nondeterministic
    language is decided by an information-processing construct in the sense of section 230 at volume
    `(n + 1) * (1 + log_c B)` with the constant base `c = 2` named - polynomial in the input length
    and only logarithmic in the state count.  The existential quantifier is run forward with no
    witness ever materialised. -/
theorem greedy_in_polyClass {B : ℕ} (N : NProfile B) {dmn : Fin B → Bool → Fin B}
    (h : N.Dominating dmn) :
    N.lang ∈ PolyClass (profileIPC (N.greedyFinProfile h) (1 + Nat.log 2 B)) :=
  profile_in_polyClass _

/-- THE PRICE WITHOUT A DOMINATOR: still polynomial in the input, exponential only in the state
    count.  `2 ^ B` states, volume `(n + 1) * (1 + log_c (2 ^ B))`, base `c = 2`. -/
theorem reach_in_polyClass {B : ℕ} (N : NProfile B) :
    N.lang ∈ PolyClass
      (profileIPC (N.reachProfile.toFinProfile) (1 + Nat.log 2 (Fintype.card (Fin B → Bool)))) :=
  profile_in_polyClass _

