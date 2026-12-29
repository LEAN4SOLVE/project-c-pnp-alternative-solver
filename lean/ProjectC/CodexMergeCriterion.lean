import Mathlib.Tactic

/-! Exact Boolean boundary relations for the criticality-preserving merge. -/

namespace ProjectC

/-!
  Exact finite boundary-relation calculus for the Hajós-type merge.

  A profile is the colouring of a deleted 3-edge, with the identified vertex
  in coordinate 0 and the two freed vertices in coordinates 1 and 2.  `sideJoin`
  is the actual relational join: the two profiles agree at the identified
  coordinate and the newly added edge is NAE.  No hypergraph theorem is hidden
  here; the definitions are the finite boundary object that a concrete merge
  checker must compute.
-/

abbrev MergeProfile := Bool × Bool × Bool

def profileMono (p : MergeProfile) : Prop :=
  p.1 = p.2.1 ∧ p.2.1 = p.2.2

def profileNae (p : MergeProfile) : Prop := ¬ profileMono p

def freedProfile (p q : MergeProfile) (skip : Fin 4) : MergeProfile :=
  match skip.1 with
  | 0 => (p.2.2, q.2.1, q.2.2)
  | 1 => (p.2.1, q.2.1, q.2.2)
  | 2 => (p.2.1, p.2.2, q.2.2)
  | _ => (p.2.1, p.2.2, q.2.1)

def constantRelation (p : MergeProfile) : Prop := profileMono p

def sideJoin (rx ry : MergeProfile → Prop) (skip : Fin 4) : Prop :=
  ∃ p q, rx p ∧ ry q ∧ p.1 = q.1 ∧ profileNae (freedProfile p q skip)

theorem forced_constant_join_is_empty
    (rx ry : MergeProfile → Prop) (skip : Fin 4)
    (hx : ∀ p, rx p → profileMono p)
    (hy : ∀ q, ry q → profileMono q) :
    ¬ sideJoin rx ry skip := by
  rintro ⟨p, q, hpx, hqy, hpq, hnae⟩
  have hp := hx p hpx
  have hq := hy q hqy
  rcases p with ⟨p0, p1, p2⟩
  rcases q with ⟨q0, q1, q2⟩
  rcases hp with ⟨hp0, hp1⟩
  rcases hq with ⟨hq0, hq1⟩
  cases p0 <;> cases p1 <;> cases p2 <;>
    cases q0 <;> cases q1 <;> cases q2 <;>
    fin_cases skip <;>
    simp_all [profileMono, profileNae, freedProfile]

theorem side_join_skip_zero_iff
    (rx : MergeProfile → Prop) :
    sideJoin rx constantRelation ⟨0, by decide⟩ ↔
      ∃ p, rx p ∧ p.1 ≠ p.2.2 := by
  constructor
  · rintro ⟨p, q, hp, hq, hpq, hnae⟩
    refine ⟨p, hp, ?_⟩
    rcases hq with ⟨hq0, hq1⟩
    simp only [profileNae, freedProfile, profileMono] at hnae
    aesop
  · rintro ⟨p, hp, hneq⟩
    refine ⟨p, (p.1, p.1, p.1), hp, ?_, ?_, ?_⟩
    · simp [constantRelation, profileMono]
    · simp
    · change ¬ (p.2.2 = p.1 ∧ p.1 = p.1)
      intro h
      exact hneq h.1.symm

theorem side_join_skip_one_iff
    (rx : MergeProfile → Prop) :
    sideJoin rx constantRelation ⟨1, by decide⟩ ↔
      ∃ p, rx p ∧ p.1 ≠ p.2.1 := by
  constructor
  · rintro ⟨p, q, hp, hq, hpq, hnae⟩
    refine ⟨p, hp, ?_⟩
    rcases hq with ⟨hq0, hq1⟩
    simp only [profileNae, freedProfile, profileMono] at hnae
    aesop
  · rintro ⟨p, hp, hneq⟩
    refine ⟨p, (p.1, p.1, p.1), hp, ?_, ?_, ?_⟩
    · simp [constantRelation, profileMono]
    · simp
    · change ¬ (p.2.1 = p.1 ∧ p.1 = p.1)
      intro h
      exact hneq h.1.symm

theorem side_join_skip_two_iff
    (rx : MergeProfile → Prop) :
    sideJoin rx constantRelation ⟨2, by decide⟩ ↔
      ∃ p, rx p ∧ ¬ profileMono p := by
  constructor
  · rintro ⟨p, q, hp, hq, hpq, hnae⟩
    refine ⟨p, hp, ?_⟩
    rcases hq with ⟨hq0, hq1⟩
    simp only [profileNae, freedProfile, profileMono] at hnae ⊢
    aesop
  · rintro ⟨p, hp, hnon⟩
    refine ⟨p, (p.1, p.1, p.1), hp, ?_, ?_, ?_⟩
    · simp [constantRelation, profileMono]
    · simp
    · change ¬ (p.2.1 = p.2.2 ∧ p.2.2 = p.1)
      intro h
      exact hnon ⟨h.2.symm.trans h.1.symm, h.1⟩

theorem side_join_skip_three_iff
    (rx : MergeProfile → Prop) :
    sideJoin rx constantRelation ⟨3, by decide⟩ ↔
      ∃ p, rx p ∧ ¬ profileMono p := by
  constructor
  · rintro ⟨p, q, hp, hq, hpq, hnae⟩
    refine ⟨p, hp, ?_⟩
    rcases hq with ⟨hq0, hq1⟩
    simp only [profileNae, freedProfile, profileMono] at hnae ⊢
    aesop
  · rintro ⟨p, hp, hnon⟩
    refine ⟨p, (p.1, p.1, p.1), hp, ?_, ?_, ?_⟩
    · simp [constantRelation, profileMono]
    · simp
    · change ¬ (p.2.1 = p.2.2 ∧ p.2.2 = p.1)
      intro h
      exact hnon ⟨h.2.symm.trans h.1.symm, h.1⟩

/-! The two symmetric forms are the ones used when the varying deletion is on
the Y side.  They are the algebraic reason that the omitted side matters. -/

theorem left_constant_join_skip_two_iff
    (ry : MergeProfile → Prop) :
    sideJoin constantRelation ry ⟨2, by decide⟩ ↔
      ∃ q, ry q ∧ q.1 ≠ q.2.2 := by
  constructor
  · rintro ⟨p, q, hp, hq, hpq, hnae⟩
    refine ⟨q, hq, ?_⟩
    rcases hp with ⟨hp0, hp1⟩
    simp only [profileNae, freedProfile, profileMono] at hnae
    aesop
  · rintro ⟨q, hq, hneq⟩
    refine ⟨(q.1, q.1, q.1), q, ?_, ?_, ?_, ?_⟩
    · simp [constantRelation, profileMono]
    · exact hq
    · rfl
    · simp only [profileNae, freedProfile, profileMono]
      intro h
      exact hneq h.2

theorem left_constant_join_skip_three_iff
    (ry : MergeProfile → Prop) :
    sideJoin constantRelation ry ⟨3, by decide⟩ ↔
      ∃ q, ry q ∧ q.1 ≠ q.2.1 := by
  constructor
  · rintro ⟨p, q, hp, hq, hpq, hnae⟩
    refine ⟨q, hq, ?_⟩
    rcases hp with ⟨hp0, hp1⟩
    simp only [profileNae, freedProfile, profileMono] at hnae
    aesop
  · rintro ⟨q, hq, hneq⟩
    refine ⟨(q.1, q.1, q.1), q, ?_, ?_, ?_, ?_⟩
    · simp [constantRelation, profileMono]
    · exact hq
    · rfl
    · simp only [profileNae, freedProfile, profileMono]
      intro h
      exact hneq h.2

/-! A useful packaged invariant.  It is deliberately stated at the boundary
relation level: proving that a concrete hypergraph supplies `hx` and `hy2` or
`hy3` is a separate, finite or structural obligation.  Once those obligations
are discharged, the exact join criterion closes both families of edge
deletions for a donor-side omission. -/

theorem rooted_safe_donor_join_criterion
    {ι κ : Type*}
    (rx : ι → MergeProfile → Prop)
    (ry : κ → MergeProfile → Prop)
    (skip : Fin 4)
    (hskip : skip = ⟨2, by decide⟩ ∨ skip = ⟨3, by decide⟩)
    (hx : ∀ i : ι, ∃ p, rx i p ∧ ¬ profileMono p)
    (hy2 : ∀ j : κ, ∃ q, ry j q ∧ q.1 ≠ q.2.2)
    (hy3 : ∀ j : κ, ∃ q, ry j q ∧ q.1 ≠ q.2.1) :
    (∀ i : ι, sideJoin (rx i) constantRelation skip) ∧
      (∀ j : κ, sideJoin constantRelation (ry j) skip) := by
  rcases hskip with rfl | rfl
  · constructor
    · intro i
      exact (side_join_skip_two_iff (rx i)).2 (hx i)
    · intro j
      exact (left_constant_join_skip_two_iff (ry j)).2 (hy2 j)
  · constructor
    · intro i
      exact (side_join_skip_three_iff (rx i)).2 (hx i)
    · intro j
      exact (left_constant_join_skip_three_iff (ry j)).2 (hy3 j)

end ProjectC
