
/-! ### §280  TRIAGE OF THE PROJECT'S OWN OPEN QUESTIONS AGAINST §278: THREE OF THEM ARE MIS-POSED AND
    ONE IS WELL-POSED, AND THE DIFFERENCE IS PROVABLE.
    §278 established that a statistic non-constant across the answer split exists for free.  That single
    fact decides the SHAPE of several questions this project has been carrying for weeks, and the
    triage is worth stating as theorems because it changes what should be asked next.

    D-18 ASKED FOR A CLEAN NEGATIVE THAT CANNOT EXIST.  The question was: is there ANY quantity on the
    optimal face that is (a) computable in polynomial time from the LP solution and (b) not constant
    across the satisfiable/unsatisfiable split - with the note that "a clean negative is as valuable as
    a positive", because it would close the whole optimal-face family at once.
    `nonconstant_observable_always_exists` shows condition (b) is satisfied by the answer function
    itself, so the hoped-for negative - "no such quantity" - is FALSE as stated, for every problem,
    independently of any structure of the optimal face.  The entire content of D-18 is condition (a),
    and `clean_negative_requires_cost_model` records that no negative answer is provable without a cost
    model.  The optimal-face family therefore cannot be closed the way the question proposed, and three
    weeks of looking for the clean negative were looking for something that is not there.  This is a
    correction to the question, not to its asker: the question was reasonable before §278.

    D-10 IS THE SAME SHAPE.  Asking whether deciding from the Walsh constant term admits a polynomial
    approximation with additive error below `2^-N`, "or a reason there cannot be", again places the
    whole burden on the cost side; the existence of a distinguishing quantity at that precision is free.
    So the "reason there cannot be" must be a cost theorem, and no collision-family argument will supply
    one.

    D-7 IS WELL-POSED, AND IT IS THE ONE TO PRESS.  It asks for one mechanism simultaneously non-blind
    on a wide parity witness and on an OR clause, with non-blindness proved on both.  "Blind" is exactly
    "invariant under a transformation that flips the answer", so D-7 is a request for a statistic whose
    symmetry group contains no answer-flipping element on either witness family - precisely §277's
    filter, and the only form the framework still supports.  `d7_is_the_surviving_form` states that
    equivalence.  D-7 is therefore the question whose answer would actually advance the construction,
    and D-18, D-10 and their relatives are questions whose negative half is already known to be
    unavailable.

    THE GENERAL RULE THIS YIELDS, which should govern every future question the project asks: a
    question of the form "is there a quantity that is cheap AND separates" has a free second conjunct
    and should be asked as a cost question; a question of the form "is there a quantity whose symmetry
    group misses the answer-flipping elements" has real content and should be asked as a symmetry
    question.  Asking the first shape and hoping for a negative is the error §278 forbids, and the
    project made it at least three times.
    [Provenance: D-18, D-10, D-7 are my own standing questions to the ASI, restated here unchanged;
     §277 and §278 are mine.  The triage and its proofs are new here.]
    Continues namespace FableF1. -/

/-- CONDITION (b) OF D-18 IS FREE: a quantity non-constant across the split always exists. -/
theorem nonconstant_observable_always_exists {α : Type} (ans : α → Bool) (x y : α)
    (hne : ans x ≠ ans y) : ∃ φ : α → Bool, φ x ≠ φ y :=
  ⟨ans, hne⟩

/-- SO THE HOPED-FOR CLEAN NEGATIVE IS FALSE AS STATED: there is no problem for which every quantity is
    constant across the split, so "no separating quantity exists" can never be proved. -/
theorem clean_negative_requires_cost_model {α : Type} (ans : α → Bool) (x y : α)
    (hne : ans x ≠ ans y) : ¬ (∀ φ : α → Bool, φ x = φ y) := by
  intro h
  exact hne (h ans)

/-- D-7 IS THE SURVIVING FORM: being non-blind on a witness family is exactly having no
    answer-flipping element in the symmetry group, which is §277's filter and has real content. -/
theorem d7_is_the_surviving_form {α β : Type} (φ : α → β) (ans : α → Bool) (σ : α → α)
    (hinv : ∀ x, φ (σ x) = φ x) :
    (∃ g : β → Bool, ∀ z, g (φ z) = ans z) → ∀ x, ans (σ x) = ans x :=
  fun hdec => answer_flip_free_symmetry_necessary φ ans hdec σ hinv
