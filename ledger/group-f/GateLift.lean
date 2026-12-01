import Mathlib.Data.BitVec
import Mathlib.Tactic

/-! Width-three moments of the punctured K4. True has spin +1. Every additional
guard is represented by the same constant-false spin. The signed mask
representation makes identification, negation and insertion of constants exact.
All finite checks below run in Lean's kernel. -/
namespace GateLift

abbrev Mask := BitVec 6
abbrev Mon := Mask × Bool -- true negates the spin product

def mul (a b : Mon) : Mon := (a.1 ^^^ b.1, a.2 ^^ b.2)
def neg (a : Mon) : Mon := (a.1,!a.2)

def moment (m : Mon) : Int :=
  let y : Int := if m.1 == 0 || m.1 == 7 then 1 else
    if m.1 == 25 || m.1 == 42 || m.1 == 52 then -1 else 0
  if m.2 then -y else y

theorem neg_moment (a : Mon) : moment (neg a) = -moment a := by
  rcases a with ⟨m,b⟩; cases b <;> simp [moment,neg]

/-- Empty support, then all distinct one-, two-, and three-edge supports. -/
def low : List Mask := [0,1,2,4,8,16,32,3,5,9,17,33,6,10,18,34,12,20,36,24,40,48,
  7,11,19,35,13,21,37,25,41,49,14,22,38,26,42,50,28,44,52,56]
def signed (l : List Mask) : List Mon := l.flatMap fun m => [(m,false),(m,true)]

def tripleCheck (a b : Mon) : Bool :=
  !(low.contains (mul a b).1) || decide (moment a + moment b - moment (mul a b) ≤ 1)

set_option maxHeartbeats 12000000 in
private theorem triples_ok :
    (signed low).all (fun a => (signed low).all (tripleCheck a)) = true := by decide +kernel

/-- Arbitrary signed monomials, including empty, repeated or constant images. -/
theorem all_product_triangles (a b : Mon) (ha : a ∈ signed low) (hb : b ∈ signed low)
    (hw : (mul a b).1 ∈ low) : moment a + moment b - moment (mul a b) ≤ 1 := by
  have row := List.all_eq_true.mp triples_ok a ha
  have item := List.all_eq_true.mp row b hb
  simpa [tripleCheck,hw] using item

def literals : List Mon := signed [0,1,2,4,8,16,32]

/-- Eight times the probability of the local event that all signed literals
    have spin +1. The other seven atoms follow by changing signs. -/
def atom8 (a b c : Mon) : Int := 1+moment a+moment b+moment c+
  moment (mul a b)+moment (mul a c)+moment (mul b c)+moment (mul (mul a b) c)

set_option maxHeartbeats 12000000 in
private theorem atoms_ok : literals.all (fun a => literals.all (fun b =>
    literals.all (fun c => decide (0 ≤ atom8 a b c)))) = true := by decide +kernel

theorem local_atoms_nonnegative (a b c : Mon) (ha : a ∈ literals)
    (hb : b ∈ literals) (hc : c ∈ literals) : 0 ≤ atom8 a b c := by
  have row := List.all_eq_true.mp atoms_ok a ha
  have col := List.all_eq_true.mp row b hb
  simpa using List.all_eq_true.mp col c hc

theorem marginalize (a b c : Mon) :
    atom8 a b c + atom8 a b (neg c) = 2*(1+moment a+moment b+moment (mul a b)) := by
  have flip (u v : Mon) : mul u (neg v) = neg (mul u v) := by
    rcases u with ⟨m,s⟩; rcases v with ⟨k,z⟩; cases s <;> cases z <;> rfl
  unfold atom8
  simp only [flip,neg_moment]
  ring

/-- The averaging law uses 64 genuine assignments to independent fair base
    bits. Every valid inequality using only pairs therefore holds. -/
def sample (state : Mask) (m : Mask) : Int :=
  ((List.range 6).foldl (fun s i => if m.getLsbD i && !state.getLsbD i then -s else s) 1)
def trueMoment64 (m : Mon) : Int :=
  ((List.range 64).map (fun i =>
    let p := sample (BitVec.ofNat 6 i) m.1
    if m.2 then -p else p)).sum

set_option maxHeartbeats 12000000 in
private theorem pairs_ok : literals.all (fun a => literals.all (fun b =>
    decide (trueMoment64 (mul a b) = 64 * moment (mul a b)))) = true := by decide +kernel

theorem global_pair_law (a b : Mon) (ha : a ∈ literals) (hb : b ∈ literals) :
    trueMoment64 (mul a b) = 64 * moment (mul a b) := by
  have row := List.all_eq_true.mp pairs_ok a ha
  simpa using List.all_eq_true.mp row b hb

def a : Mon := (1,false)
def b : Mon := (2,false)
def c : Mon := (4,false)
def d : Mon := (8,false)
def e : Mon := (16,false)
def f : Mon := (32,false)
def h : Mon := neg a
def z : Mon := (0,true)
def w (_i : Nat) : Mon := (0,true)

-- Events corresponding to the forbidden patterns, with odd bit charge at 0.
def oddViol (u v r : Mon) := [atom8 (neg u) (neg v) (neg r),atom8 u v (neg r),
  atom8 u (neg v) r,atom8 (neg u) v r]
def evenViol (u v r : Mon) := [atom8 u (neg v) (neg r),atom8 (neg u) v (neg r),
  atom8 (neg u) (neg v) r,atom8 u v r]
def coreAtoms := (oddViol a b c).tail ++ evenViol a d e ++ evenViol b d f ++ evenViol c e f ++
  [atom8 (neg z) (neg a) (neg h),atom8 h (neg b) (neg c)]

theorem core_zero : coreAtoms = List.replicate 17 0 := by decide +kernel
theorem distance_twice (t : Nat) :
    (([a,b,c,d,e,f,h,z].map (fun v => 1+moment v)).sum : Int) +
      ((List.range t).map (fun i => 1+moment (w i))).sum = 7 := by
  have hz (i : Nat) : 1+moment (w i) = 0 := rfl
  simp only [hz,List.map_const',List.sum_replicate,nsmul_zero,add_zero]
  decide

/-- Every clause of a separate arbitrary input is activated by the same forced
switch. Splitting its four-literal gated OR uses one private auxiliary bit. -/
def activated (switch x y v aux : Bool) : Bool :=
  (!switch || x || aux) && (!aux || y || v)

theorem split_active (x y v : Bool) :
    (∃ u : Bool, activated true x y v u = true) ↔ (x || y || v) = true := by
  decide +revert

/-- The projection to the original variables is exactly the given formula's
model set whenever the forcing gadget is used. GroupFReview.gated_forces_switch
and gated_reachable supply the two hypotheses for the 17-clause K4 gadget. -/
theorem arbitrary_residual {J : Type*} (gate : Bool → Prop) (attains : gate true)
    (forces : ∀ b, gate b → b = true) (x y v : J → Bool) :
    (∃ switch, gate switch ∧ ∃ u : J → Bool, ∀ j,
       activated switch (x j) (y j) (v j) (u j) = true) ↔
       ∀ j, (x j || y j || v j) = true := by
  constructor
  · rintro ⟨switch,hg,u,hu⟩ j
    have hs := forces switch hg
    exact (split_active _ _ _).1 ⟨u j, hs ▸ hu j⟩
  · intro h
    choose u hu using fun j => (split_active (x j) (y j) (v j)).2 (h j)
    exact ⟨true,attains,u,hu⟩

/-- The two guarded clauses have a short resolvent that exposes the activation
switch to a subsequent parity check. The proof uses only Boolean case analysis. -/
theorem bridge_resolvent (z a b c h : Bool) :
    ((z || a || h) && (!h || b || c)) = true → (z || a || b || c) = true := by
  decide +revert

theorem boundary_even (a b c d e f : Bool) :
    (a ^^ d ^^ e) = false → (b ^^ d ^^ f) = false → (c ^^ e ^^ f) = false →
    (a ^^ b ^^ c) = false := by decide +revert

theorem impossible_literal (b c : Mon) : atom8 z b c = 0 := by
  have left (m : Mon) : mul z m = neg m := by
    rcases m with ⟨m,s⟩; cases s <;> simp [mul,neg,z]
  have flip (m n : Mon) : mul (neg m) n = neg (mul m n) := by
    rcases m with ⟨m,s⟩; rcases n with ⟨k,t⟩; cases s <;> cases t <;> rfl
  have val : moment z = -1 := rfl
  simp only [atom8,val,left,flip,neg_moment]
  ring

theorem guard_zero (i : Nat) : atom8 z (neg (w i)) d = 0 ∧ atom8 z (neg (w i)) (neg d) = 0 :=
  ⟨impossible_literal _ _,impossible_literal _ _⟩

/-- In the LP witness z=false and u=false. The original variables may all be
fixed arbitrarily, including at the supplied centre. Both clauses cost zero. -/
theorem arbitrary_residual_invisible (x y v : Mon) :
    atom8 z (neg x) (neg z) = 0 ∧ atom8 z (neg y) (neg v) = 0 :=
  ⟨impossible_literal _ _,impossible_literal _ _⟩

#print axioms arbitrary_residual
#print axioms arbitrary_residual_invisible
#print axioms all_product_triangles
#print axioms local_atoms_nonnegative
#print axioms global_pair_law
#print axioms core_zero
#print axioms distance_twice
end GateLift
