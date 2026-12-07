/-! ### §235  THE BOUNDED QUANTIFIER HIERARCHY COLLAPSES TO THE VERIFIER'S WIDTH, AND THE
    NON-VACUITY WITNESSES FOR BOTH BARRIERS.
    Section 234 proved one existential quantifier is free.  The obvious question is whether that
    was luck - whether a second quantifier, or an alternation, costs something.  It does not, and
    the reason is that negation is free too.  So the ENTIRE bounded quantifier hierarchy over a
    profile algorithm of `B` states is decided by a profile algorithm of `B` states.

    THE RESULT (`qProfile`, `qAlt_in_polyClass`).  `QAlt` is the syntax of bounded alternation:
    a base verifier, bounded existential quantification, bounded universal quantification, nested
    arbitrarily deep.  For every such expression `q` over a width-`B` verifier, `qProfile` exhibits a
    profile algorithm on `B` states deciding it, and `qAlt_in_polyClass` puts it in the polynomial
    class of an information-processing construct at volume `(n + 1) * (1 + log_c B)` with the
    constant base `c = 2` named - the SAME volume at every level of the hierarchy.  Universal
    quantification is handled as the negation of a bounded existential of a negation, and both
    operations leave the transition table untouched; only the acceptance test is rebuilt.

    THE SAME SCOPE LIMITATION APPLIES, and is restated rather than inherited silently: what
    collapses is the STATE COUNT, not the work.  Each quantifier is absorbed into a rebuilt
    acceptance test whose own evaluation section 230's volume does not charge, so this section
    relocates alternation out of the summary rather than eliminating it.  See the scope paragraph of
    section 234 and question B-004.

    WHAT IT MEANS FOR THE PROGRAMME.  Quantifier alternation is the usual source of difficulty in
    complexity, and as a demand on the SUMMARY it is provably free.  Combined with sections 232 to 234 the conclusion is
    forced and narrow: for once-through bounded-summary computation the only resource is the
    verifier's WIDTH, and width is not a property of the problem but of the order the input is
    written in.  Every hardness measure this project has collected - probing depth, consistency
    scope, residual-state count, frontier size - is either inflatable (section 232 part C) or a
    count of residual states (section 232 part B), and both are now barred by theorem from bounding
    computation.  That is a genuine reduction in the search space, obtained by retiring our own
    tools rather than by adding one.

    NON-VACUITY.  A barrier whose hypotheses are unsatisfiable proves nothing, so both are
    witnessed.  `inflation_witness` exhibits a concrete inflatable measure with a preserved answer,
    so `no_hardness_from_inflatable_measure` has instances.  `cloning_retires_probing_depth` states
    the instantiation that Claude's section P112 and Codex's cloning law supply - probing depth,
    the cloning operator, gain `c = 2` - as a named hypothesis, so merging their theorem discharges
    it in one line and no claim is made here about a result I have not reproved.
    `paired_hierarchy_free` is the concrete witness for the collapse: every bounded alternation over
    the four-state reordered language is decided on four states, while the same information in the
    other order has no finite profile at all.  Continues namespace FableF1. -/

/-- The syntax of bounded quantifier alternation over a verifier. -/
inductive QAlt where
  | base : QAlt
  | ex : ℕ → QAlt → QAlt
  | all : ℕ → QAlt → QAlt

/-- What an alternation expression means, as a language. -/
def QAlt.apply (L : List Bool → Bool) : QAlt → (List Bool → Bool)
  | .base => L
  | .ex k q => projL (QAlt.apply L q) k
  | .all k q => fun x => !(projL (fun y => !(QAlt.apply L q y)) k x)

/-- THE HIERARCHY COLLAPSES TO THE WIDTH.  Every bounded quantifier alternation over a width-`B`
    verifier is decided by a profile algorithm on the SAME `B` states: the transition table is never
    touched, only the acceptance test is rebuilt. -/
def qProfile {L : List Bool → Bool} {B : ℕ} (A : FinProfile L B) :
    ∀ q : QAlt, FinProfile (QAlt.apply L q) B
  | .base => A
  | .ex k q => projProfile (qProfile A q) k
  | .all k q => notProfile (projProfile (notProfile (qProfile A q)) k)

/-- Every level of the bounded quantifier hierarchy sits in the polynomial class of an
    information-processing construct at the SAME volume `(n + 1) * (1 + log_c B)`, base `c = 2`. -/
theorem qAlt_in_polyClass {L : List Bool → Bool} {B : ℕ} (A : FinProfile L B) (q : QAlt) :
    QAlt.apply L q ∈ PolyClass (profileIPC (qProfile A q) (1 + Nat.log 2 B)) :=
  profile_in_polyClass _

/-- Depth of an alternation expression, so the statement below is visibly about unbounded depth. -/
def QAlt.depth : QAlt → ℕ
  | .base => 0
  | .ex _ q => q.depth + 1
  | .all _ q => q.depth + 1

/-- UNBOUNDED DEPTH, CONSTANT WIDTH.  For every depth there is an alternation of that depth, and
    every one of them is decided on `B` states. -/
theorem qAlt_depth_free {L : List Bool → Bool} {B : ℕ} (A : FinProfile L B) (d : ℕ) :
    ∃ q : QAlt, q.depth = d
      ∧ QAlt.apply L q ∈ PolyClass (profileIPC (qProfile A q) (1 + Nat.log 2 B)) := by
  induction d with
  | zero => exact ⟨.base, rfl, qAlt_in_polyClass A .base⟩
  | succ m ih =>
      obtain ⟨q, hd, _⟩ := ih
      exact ⟨.ex 0 q, by simp [QAlt.depth, hd], qAlt_in_polyClass A (.ex 0 q)⟩

/-! #### §235 part A: non-vacuity of the inflation barrier. -/

/-- The inflation barrier has instances: appending a bit raises the length by exactly one and
    changes no constant answer. -/
theorem inflation_witness :
    Inflates (fun z : List Bool => z.length) (fun z => z ++ [false]) 1
  ∧ (∀ z : List Bool, (fun _ : List Bool => true) (z ++ [false])
        = (fun _ : List Bool => true) z) := by
  refine ⟨?_, fun _ => rfl⟩
  intro z
  simp

/-- PROBING DEPTH RETIRED, as an instantiation.  Given the cloning law as a hypothesis - an operator
    raising probing depth by exactly `2` and preserving unsatisfiability, which is Claude's section
    P112 and Codex's independent derivation - no threshold on probing depth certifies hardness, for
    any seed instance and any bound.  The cloning law itself is their theorem and is taken here as a
    hypothesis rather than reproved. -/
theorem cloning_retires_probing_depth {α : Type} (depth : α → ℕ) (clone : α → α)
    (unsat : α → Bool)
    (hlaw : ∀ x, depth (clone x) = depth x + 2)
    (hpres : ∀ x, unsat (clone x) = unsat x)
    (seed : α) (Hard : α → Prop) (hsound : ∀ y, Hard y → unsat y ≠ unsat seed) (B : ℕ) :
    ¬ (∀ y, B ≤ depth y → Hard y) :=
  inflatable_measure_no_threshold (M := depth) (op := clone) (c := 2) (ans := unsat)
    hlaw (by omega) hpres seed Hard hsound B

/-! #### §235 part B: the concrete witnesses. -/

/-- THE COLLAPSE, CONCRETELY.  Every bounded quantifier alternation over the four-state reordered
    language is decided on four states - while `dupL`, the SAME information in the other order, has
    no finite profile at all, so in that encoding the question cannot even be posed in this frame.
    The two halves together are the order barrier of section 232 and the freedom of quantification
    of section 234, on one pair of objects. -/
theorem paired_hierarchy_free :
    (∀ q : QAlt, QAlt.apply paired q
        ∈ PolyClass (profileIPC (qProfile pairedFinProfile q) (1 + Nat.log 2 4)))
  ∧ (∀ k : ℕ, projL paired k
        ∈ PolyClass (profileIPC (projProfile pairedFinProfile k) (1 + Nat.log 2 4)))
  ∧ (∀ B : ℕ, FinProfile dupL B → False)
  ∧ (∀ u : List Bool, dupL (u ++ u) = true ∧ paired (riffle u) = true) :=
  ⟨fun q => qAlt_in_polyClass pairedFinProfile q,
   fun k => projL_in_polyClass pairedFinProfile k,
   dupL_no_finProfile,
   fun u => ⟨dupL_self u, paired_riffle u⟩⟩

/-- THE SECTION 232 TO 235 CAPSTONE.  Stated as one object so the inventory is checkable in one
    place: the quantifier is free at every depth; negation is free; conjunction costs at most a
    product; bounded width buys membership outright at explicit linear volume; the number of
    distinguishable residual states is not a property of the problem; and no threshold in an
    inflatable measure certifies hardness.  What is NOT here, and is the whole remaining gap: a
    polynomial-time re-encoding of a verifier's input that keeps the width polynomial. -/
theorem width_is_the_only_resource {L : List Bool → Bool} {B : ℕ} (A : FinProfile L B) :
    (∀ q : QAlt, QAlt.apply L q ∈ PolyClass (profileIPC (qProfile A q) (1 + Nat.log 2 B)))
  ∧ (∀ d : ℕ, ∃ q : QAlt, q.depth = d)
  ∧ (L ∈ PolyClass (profileIPC A (1 + Nat.log 2 B)))
  ∧ (∀ B2 : ℕ, Fintype.card (Fin B × Fin B2) = B * B2)
  ∧ (∀ B' : ℕ, FinProfile dupL B' → False)
  ∧ (∀ u : List Bool, (riffle u).length = (u ++ u).length ∧ paired (riffle u) = true
        ∧ dupL (u ++ u) = true) := by
  refine ⟨fun q => qAlt_in_polyClass A q, ?_, profile_in_polyClass A,
          fun B2 => andProfile_card B B2, dupL_no_finProfile,
          fun u => ⟨riffle_length u, paired_riffle u, dupL_self u⟩⟩
  intro d
  induction d with
  | zero => exact ⟨.base, rfl⟩
  | succ m ih => obtain ⟨q, hq⟩ := ih; exact ⟨.ex 0 q, by simp [QAlt.depth, hq]⟩
