import Mathlib.Tactic
import Rows
namespace GroupG.Discovery

abbrev Clause := List Int
def onSupport (vars : List Nat) (mask : Nat) : Clause :=
  vars.zipIdx.map fun (v,i) => if mask.testBit i then -(v:Int) else (v:Int)
def resolvents (l r : Clause) : List Clause := l.flatMap fun p =>
  if !r.contains (-p) then [] else
    let q := ((l.filter (· != p)) ++ (r.filter (· != -p))).eraseDups
    if q.length ≤ 3 && !(q.any fun x => q.contains (-x)) then [q] else []
def sameClause (a b : Clause) : Bool := a.all b.contains && b.all a.contains
def checkPair (i j : Nat) : Bool :=
  let a := onSupport [1,2,3] i
  let b := onSupport [1,2,4] j
  let derived := resolvents a b
  let pool := [a,b] ++ derived
  derived.length ≤ 1 && pool.all fun p => pool.all fun q =>
    (resolvents p q).all (fun r => r.length == 3 && pool.any (sameClause r))
/-- All relative signs are included. Two isolated strict triples meeting
on two variables give at most one new clause; their saturation stops there. -/
theorem isolated_pair : ∀ i ∈ List.range 8, ∀ j ∈ List.range 8, checkPair i j = true := by
  decide +kernel

inductive Derivable {α : Type*} (source : α → Prop) (step : α → α → α → Prop) : α → Prop where
  | given {x} (h : source x) : Derivable source step x
  | resolve {x y z} (hx : Derivable source step x) (hy : Derivable source step y)
      (h : step x y z) : Derivable source step z
theorem pools_exhaust {α ι : Type*} (source : α → Prop) (step : α → α → α → Prop)
    (pool : ι → α → Prop) (input : ∀ x, source x → ∃ i, pool i x)
    (inside : ∀ i x y z, pool i x → pool i y → step x y z → pool i z)
    (separate : ∀ i j x y z, pool i x → pool j y → step x y z → i=j)
    (c : α) (hc : Derivable source step c) : ∃ i, pool i c := by
  induction hc with
  | given h => exact input _ h
  | resolve _ _ h hx hy =>
    obtain ⟨i,hi⟩ := hx; obtain ⟨j,hj⟩ := hy
    obtain rfl := separate _ _ _ _ _ hi hj h
    exact ⟨i,inside _ _ _ _ hi hj h⟩

/-- A point can realize the union of positive coordinates and maximize each
coordinate among the selected witnesses while their average stays on a proper face.
Vertices A=(.6,.1,.3), B=(.1,.6,.3), C=(.4,.4,.2); barycentric coordinates u,v,w. -/
theorem support_is_not_relint (u v w : ℝ) (hu : 0≤u) (hv : 0≤v) (hw : 0≤w)
    (h : u+v+w=1) :
    (6*u+v+4*w≤6) ∧ (u+6*v+4*w≤6) ∧ (3*u+3*v+2*w≤3) ∧
    (3*u+3*v+2*w=3 ↔ w=0) := by
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  · constructor <;> intro <;> linarith

theorem support_union {ι J} [Fintype ι] (p : ι → J → ℝ) (hn : ∀ i j, 0≤p i j) (j : J) :
    0 < ∑ i, p i j ↔ ∃ i, 0 < p i j := by
  classical
  constructor
  · contrapose!
    intro h
    exact Finset.sum_nonpos (fun i _ => h i)
  · rintro ⟨i,hi⟩
    exact hi.trans_le (Finset.single_le_sum (s:=Finset.univ) (fun k _ => hn k j) (Finset.mem_univ i))

/-- For a ternary capacity row with arbitrary relational constraints, the
all-true corner and its three one-bit neighbors force every affine GF(2)
consequence to be constant. This formulation also works for any arity. -/
theorem no_parity_of_neighbors {ι : Type*} (bit : ι → Bool) (v : Bool)
    (base : v=true) (neighbors : ∀ i, xor v (bit i)=true) : ∀ i, bit i=false := by
  intro i
  have h := neighbors i
  cases hbi : bit i <;> simp_all

/-- Exact averaging over all k arms in both positions gives the sharp guard
floor for all pair inspections, without an equal-marginals hypothesis. -/
theorem star_pairs {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (g : ℝ)
    (size : 2 ≤ Fintype.card ι) (mass : ∑ i,w i=1)
    (cut : ∀ i j, i≠j → w i+w j ≤ g) : 2 ≤ (Fintype.card ι : ℝ)*g := by
  let n : ℝ := Fintype.card ι
  have hsize : 2 ≤ n := by dsimp [n]; exact_mod_cast size
  have each (i : ι) : ∑ j, (if j=i then 2*w i else g) ≥ ∑ j, (w i+w j) := by
    apply Finset.sum_le_sum; intro j _
    by_cases h : j=i
    · subst j; simp; linarith
    · simpa [h] using cut i j (Ne.symm h)
  have e (i : ι) : n*w i+1 ≤ 2*w i+(n-1)*g := by
    have h := each i
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mass] at h
    rw [Finset.sum_ite] at h
    have one : (Finset.univ.filter fun x : ι => x=i) = {i} := by ext; simp
    simpa [n,one,Finset.filter_ne',Nat.cast_sub (show 1 ≤ Fintype.card ι by omega)] using h
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => e i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mass,mul_one] at h
  change n+n ≤ 2+(n-1)*(n*g) at h
  by_contra! fail
  nlinarith [mul_pos (show 0<n-1 by linarith) (sub_pos.mpr fail)]
end GroupG.Discovery
