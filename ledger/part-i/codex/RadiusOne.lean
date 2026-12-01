import Std

/-! A standalone companion to the component decoder. The pair clauses recognize
the centres of radius-one solution balls for strict 3-CNF. -/
namespace RadiusOne

def pairs (a b c : Bool) : Bool := (a || b) && (a || c) && (b || c)

theorem bit_check (a b c : Bool) :
    pairs a b c = true ↔ (a || b || c) = true ∧ (!a || b || c) = true ∧
      (a || !b || c) = true ∧ (a || b || !c) = true := by
  cases a <;> cases b <;> cases c <;> decide

def toggle {V : Type} [DecidableEq V] (x : V → Bool) (v i : V) : Bool :=
  if i = v then !(x i) else x i

theorem opposite (a s : Bool) : ((!a) == s) = !(a == s) := by
  cases a <;> cases s <;> decide

structure Clause (V : Type) where
  a : V
  b : V
  c : V
  sa : Bool
  sb : Bool
  sc : Bool

def Clause.sat {V : Type} (t : Clause V) (x : V → Bool) : Bool :=
  (x t.a == t.sa) || (x t.b == t.sb) || (x t.c == t.sc)

def Clause.strong {V : Type} (t : Clause V) (x : V → Bool) : Bool :=
  pairs (x t.a == t.sa) (x t.b == t.sb) (x t.c == t.sc)

theorem clause_ball {V : Type} [DecidableEq V] (t : Clause V) (x : V → Bool)
    (ab : t.a ≠ t.b) (ac : t.a ≠ t.c) (bc : t.b ≠ t.c) :
    t.strong x = true ↔ t.sat x = true ∧ ∀ v, t.sat (toggle x v) = true := by
  rw [Clause.strong, bit_check]
  constructor
  · rintro ⟨center, left, middle, right⟩
    refine ⟨center, fun v => ?_⟩
    by_cases a : t.a = v
    · subst v
      simpa [Clause.sat, toggle, ab.symm, ac.symm, opposite] using left
    by_cases b : t.b = v
    · subst v
      simpa [Clause.sat, toggle, ab, bc.symm, opposite] using middle
    by_cases c : t.c = v
    · subst v
      simpa [Clause.sat, toggle, ac, bc, opposite] using right
    · simpa [Clause.sat, toggle, a, b, c] using center
  · rintro ⟨center, neighbor⟩
    refine ⟨center, ?_, ?_, ?_⟩
    · simpa [Clause.sat, toggle, ab.symm, ac.symm, opposite] using neighbor t.a
    · simpa [Clause.sat, toggle, ab, bc.symm, opposite] using neighbor t.b
    · simpa [Clause.sat, toggle, ac, bc, opposite] using neighbor t.c

theorem formula_ball {V J : Type} [DecidableEq V] (f : J → Clause V) (x : V → Bool)
    (strict : ∀ j, (f j).a ≠ (f j).b ∧ (f j).a ≠ (f j).c ∧ (f j).b ≠ (f j).c) :
    (∀ j, (f j).strong x = true) ↔
      (∀ j, (f j).sat x = true) ∧ ∀ v j, (f j).sat (toggle x v) = true := by
  have clause j := clause_ball (f j) x (strict j).1 (strict j).2.1 (strict j).2.2
  constructor
  · intro h
    exact ⟨fun j => ((clause j).1 (h j)).1, fun v j => ((clause j).1 (h j)).2 v⟩
  · rintro ⟨h, neighbors⟩ j
    exact (clause j).2 ⟨h j, fun v => neighbors v j⟩


def majority (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

theorem majority_lit (x y z s : Bool) :
    (majority x y z == s) = majority (x == s) (y == s) (z == s) := by decide +revert

theorem majority_pairs (a b c d e f g h i : Bool) :
    pairs a b c = true → pairs d e f = true → pairs g h i = true →
    pairs (majority a d g) (majority b e h) (majority c f i) = true := by decide +revert

theorem centers_closed {V J : Type} (f : J → Clause V) (x y z : V → Bool)
    (hx : ∀ j, (f j).strong x = true) (hy : ∀ j, (f j).strong y = true)
    (hz : ∀ j, (f j).strong z = true) :
    ∀ j, (f j).strong (fun v => majority (x v) (y v) (z v)) = true := by
  intro j
  simp only [Clause.strong, majority_lit]
  exact majority_pairs _ _ _ _ _ _ _ _ _ (hx j) (hy j) (hz j)

def votePorts (x y z : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (majority x.1 y.1 z.1, majority x.2.1 y.2.1 z.2.1, majority x.2.2 y.2.2 z.2.2)

/-- Auxiliary variables do not make a majority-compatible projection of a
    closed family of witnesses represent the satisfying raw ports of 3-OR. -/
theorem no_or_projection {W : Type} (good : W → Prop) (ports : W → Bool × Bool × Bool)
    (combine : W → W → W → W)
    (closed : ∀ x y z, good x → good y → good z → good (combine x y z))
    (reads : ∀ x y z, ports (combine x y z) = votePorts (ports x) (ports y) (ports z)) :
    ¬ (∀ a b c : Bool, (a || b || c) = true ↔ ∃ w, good w ∧ ports w = (a,b,c)) := by
  intro represents
  obtain ⟨x,hx,px⟩ := (represents true false false).mp rfl
  obtain ⟨y,hy,py⟩ := (represents false true false).mp rfl
  obtain ⟨z,hz,pz⟩ := (represents false false true).mp rfl
  have bad := (represents false false false).mpr
    ⟨combine x y z, closed x y z hx hy hz, by rw [reads, px, py, pz]; rfl⟩
  contradiction

abbrev Triple := Bool × Bool × Bool

def seenPair (S : Triple → Prop) (i j : Triple → Bool) (w : Triple) : Prop :=
  ∃ u, S u ∧ i u = i w ∧ j u = j w

def envelope (S : Triple → Prop) (w : Triple) : Prop :=
  seenPair S Prod.fst (fun v => v.2.1) w ∧
  seenPair S Prod.fst (fun v => v.2.2) w ∧
  seenPair S (fun v => v.2.1) (fun v => v.2.2) w

private theorem two_majorities (a b c d e f : Bool) :
    (a = majority a b c ∧ d = majority d e f) ∨
    (b = majority a b c ∧ e = majority d e f) ∨
    (c = majority a b c ∧ f = majority d e f) := by decide +revert

private theorem select_pair (S : Triple → Prop) (i j : Triple → Bool) (x y z : Triple)
    (hx : S x) (hy : S y) (hz : S z) :
    ∃ u, S u ∧ i u = majority (i x) (i y) (i z) ∧ j u = majority (j x) (j y) (j z) := by
  rcases two_majorities (i x) (i y) (i z) (j x) (j y) (j z) with h | h | h
  · exact ⟨x,hx,h⟩
  · exact ⟨y,hy,h⟩
  · exact ⟨z,hz,h⟩

/-- On a ternary relation, one application of majority is precisely its entire
    binary projection envelope. Every irreducible hole has a three-tuple witness. -/
theorem envelope_iff_vote (S : Triple → Prop) (w : Triple) :
    envelope S w ↔ ∃ x, S x ∧ ∃ y, S y ∧ ∃ z, S z ∧ votePorts x y z = w := by
  constructor
  · rintro ⟨⟨x,hx,a,b⟩,⟨y,hy,c,d⟩,⟨z,hz,e,f⟩⟩
    refine ⟨x,hx,y,hy,z,hz,?_⟩
    change x.1 = w.1 at a
    change x.2.1 = w.2.1 at b
    change y.1 = w.1 at c
    change y.2.2 = w.2.2 at d
    change z.2.1 = w.2.1 at e
    change z.2.2 = w.2.2 at f
    have left (v u : Bool) : majority v v u = v := by decide +revert
    have mid (v u : Bool) : majority v u v = v := by decide +revert
    have right (v u : Bool) : majority u v v = v := by decide +revert
    unfold votePorts
    rw [a,b,c,d,e,f,left,mid,right]
  · rintro ⟨x,hx,y,hy,z,hz,rfl⟩
    exact ⟨select_pair S Prod.fst (fun v => v.2.1) x y z hx hy hz,
      select_pair S Prod.fst (fun v => v.2.2) x y z hx hy hz,
      select_pair S (fun v => v.2.1) (fun v => v.2.2) x y z hx hy hz⟩

/-- A single fresh positive literal supplies the third distinct port for every
    binary clause. Its robust-centre requirement projects back to the binary CNF. -/
theorem common_padding {J : Type} (a b : J → Bool) :
    (∃ z : Bool, ∀ j, pairs (a j) (b j) z = true) ↔ ∀ j, (a j || b j) = true := by
  have weak (u v z : Bool) : pairs u v z = true → (u || v) = true := by decide +revert
  have pad (u v : Bool) : pairs u v true = (u || v) := by decide +revert
  constructor
  · rintro ⟨z,h⟩ j
    exact weak _ _ _ (h j)
  · intro h
    exact ⟨true, fun j => (pad _ _).trans (h j)⟩

/-- Resolving one existential pivot preserves the represented relation. For a
    binary clause its remainder is one literal or false, so each result is binary. -/
theorem forget_pivot {I J : Type} (A : I → Prop) (B : J → Prop) :
    (∃ p : Bool, (∀ i, p = true ∨ A i) ∧ (∀ j, p = false ∨ B j)) ↔
      ∀ i j, A i ∨ B j := by
  classical
  constructor
  · rintro ⟨p,h,k⟩ i j
    cases p with
    | false => exact Or.inl ((h i).resolve_left (by decide))
    | true => exact Or.inr ((k j).resolve_left (by decide))
  · intro h
    by_cases all : ∀ i, A i
    · exact ⟨false, fun i => Or.inr (all i), fun _ => Or.inl rfl⟩
    · obtain ⟨i, hi⟩ := Classical.not_forall.mp all
      exact ⟨true, fun _ => Or.inl rfl, fun j => Or.inr ((h i j).resolve_left hi)⟩

#print axioms RadiusOne.forget_pivot
#print axioms RadiusOne.common_padding
#print axioms RadiusOne.envelope_iff_vote
#print axioms RadiusOne.formula_ball
#print axioms RadiusOne.centers_closed
#print axioms RadiusOne.no_or_projection
end RadiusOne
