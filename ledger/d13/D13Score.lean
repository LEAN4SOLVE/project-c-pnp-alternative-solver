import Mathlib.Tactic
namespace D13.Score
def spin (b : Bool) : ℤ := if b then 1 else -1
theorem clause_indicator (a b c x y z : Bool) :
    (1+spin a*spin x)*(1+spin b*spin y)*(1+spin c*spin z) =
      (if a=x ∧ b=y ∧ c=z then (8:ℤ) else 0) := by decide +revert
def second : List ℤ → ℤ
  | [] => 0
  | x::xs => x*xs.sum+second xs
def third : List ℤ → ℤ
  | [] => 0
  | x::xs => x*second xs+third xs
theorem quadratic_identity (xs : List ℤ) : 2*second xs=xs.sum^2-(xs.map fun x => x^2).sum := by
  induction xs with
  | nil => simp [second]
  | cons x xs ih => simp only [second,List.sum_cons,List.map_cons]; linarith only [ih]
theorem cubic_identity (xs : List ℤ) : 6*third xs=xs.sum^3-3*xs.sum*(xs.map fun x => x^2).sum+
    2*(xs.map fun x => x^3).sum := by
  induction xs with
  | nil => simp [third]
  | cons x xs ih => simp only [third,List.sum_cons,List.map_cons]; linear_combination ih + 3*x*quadratic_identity xs
theorem spin_powers (a : ℤ) (b : Bool) : (a*spin b)^2=a^2 ∧ (a*spin b)^3=a^3*spin b := by
  cases b <;> simp [spin]; ring
theorem score_rewrite (xs : List ℤ) (c fields u v g d : ℤ) :
    6*v*d*(c+fields)+6*u*d*second xs+6*g*v*third xs =
    6*v*d*(c+fields)+3*u*d*(xs.sum^2-(xs.map fun x => x^2).sum)+
    g*v*(xs.sum^3-3*xs.sum*(xs.map fun x => x^2).sum+2*(xs.map fun x => x^3).sum) := by
  linear_combination 3*u*d*quadratic_identity xs + g*v*cubic_identity xs
abbrev Item := ℤ × ℤ
def options (a b : Option ℤ) : Option ℤ :=
  match a,b with
  | none,z | z,none => z
  | some x,some y => some (min x y)
def below (v : Option ℤ) (t : ℤ) := ∃ c, v=some c ∧ c≤t
theorem below_options (a b : Option ℤ) (t : ℤ) : below (options a b) t ↔ below a t ∨ below b t := by
  cases a <;> cases b <;> simp [options,below,min_le_iff]
theorem below_add (v : Option ℤ) (h t : ℤ) : below (v.map (·+h)) t ↔ below v (t-h) := by
  cases v <;> simp [below]; omega
def table : List Item → ℤ → Option ℤ
  | [],k => if k=0 then some 0 else none
  | (w,h)::xs,k => options ((table xs (k-w)).map (·+h)) ((table xs (k+w)).map (·+(-h)))
def image : List Item → Finset (ℤ × ℤ)
  | [] => {(0,0)}
  | (w,h)::xs => ((image xs).image fun p => (p.1+w,p.2+h)) ∪ ((image xs).image fun p => (p.1-w,p.2-h))
theorem table_exact (xs : List Item) (k t : ℤ) : below (table xs k) t ↔ ∃ p∈image xs, p.1=k ∧ p.2≤t := by
  induction xs generalizing k t with
  | nil => by_cases h : k=0 <;> simp [table,image,below,h,eq_comm]
  | cons a xs ih =>
    obtain ⟨w,h⟩ := a
    simp only [table,below_options,below_add,ih,image,Finset.mem_union,Finset.mem_image]
    constructor
    · rintro (⟨p,hp,hk,ht⟩|⟨p,hp,hk,ht⟩)
      · exact ⟨_,Or.inl ⟨p,hp,rfl⟩,show p.1+w=k by omega,show p.2+h≤t by omega⟩
      · exact ⟨_,Or.inr ⟨p,hp,rfl⟩,show p.1-w=k by omega,show p.2-h≤t by omega⟩
    · rintro ⟨_,(⟨p,hp,rfl⟩|⟨p,hp,rfl⟩),hk,ht⟩
      · exact Or.inl ⟨p,hp,by dsimp at hk; omega,by dsimp at ht; omega⟩
      · exact Or.inr ⟨p,hp,by dsimp at hk; omega,by dsimp at ht; omega⟩
theorem profile_decides (xs : List Item) (profile : ℤ → ℤ) (t : ℤ) :
    (∃ k, below (table xs k) (t-profile k)) ↔ ∃ p∈image xs, p.2+profile p.1≤t := by
  simp only [table_exact]
  constructor
  · rintro ⟨k,p,hp,rfl,h⟩; exact ⟨p,hp,by omega⟩
  · rintro ⟨p,hp,h⟩; exact ⟨p.1,p,hp,rfl,by omega⟩
theorem reachable_bound (xs : List Item) (p : ℤ × ℤ) (hp : p∈image xs) :
    |p.1| ≤ (xs.map (fun a => |a.1|)).sum := by
  induction xs generalizing p with
  | nil =>
    have eq : p=(0,0) := by simpa [image] using hp
    subst p; simp
  | cons a xs ih =>
    obtain ⟨w,h⟩ := a
    simp only [image,Finset.mem_union,Finset.mem_image] at hp
    rcases hp with ⟨q,hq,rfl⟩|⟨q,hq,rfl⟩
    · have h := ih q hq; have g := abs_add_le q.1 w
      simp only [List.map_cons,List.sum_cons]; omega
    · have h := ih q hq; have g := abs_sub q.1 w
      simp only [List.map_cons,List.sum_cons]; omega
end D13.Score

namespace D13.Balanced
open D13.Score
abbrev Triple (V : Type*) := V × V × V
def edges {V} (t : Triple V) : List (V × V) := [(t.1,t.2.1),(t.1,t.2.2),(t.2.1,t.2.2)]
def pairs {V} : List V → List (V × V)
  | [] => []
  | i::xs => (xs.map fun j => (i,j)) ++ pairs xs
def pairScore {V} (z : V → ℤ) (p : V × V) := z p.1*z p.2
def rowScore {V} (z : V → ℤ) (t : Triple V) := 1+((edges t).map (pairScore z)).sum
def monochrome {V} (b : V → Bool) (t : Triple V) := (b t.1 == b t.2.1) && (b t.1 == b t.2.2)
theorem row_score {V} (b : V → Bool) (t : Triple V) :
    rowScore (spin ∘ b) t=4*(if monochrome b t then 1 else 0) := by
  cases h₀ : b t.1 <;> cases h₁ : b t.2.1 <;> cases h₂ : b t.2.2 <;>
    simp [rowScore,edges,pairScore,Function.comp_def,spin,monochrome,h₀,h₁,h₂]
theorem allpairs {V} (z : V → ℤ) (vs : List V) : ((pairs vs).map (pairScore z)).sum=second (vs.map z) := by
  induction vs with
  | nil => simp [pairs,second]
  | cons v vs ih =>
    simp only [pairs,List.map_append,List.sum_append,List.map_map,List.map_cons,second,ih]
    congr 1
    clear ih
    induction vs with
    | nil => simp
    | cons w ws hw =>
      simp only [List.map_cons,List.sum_cons,Function.comp_apply,pairScore]
      simp only [Function.comp_def,pairScore] at hw
      rw [mul_add]; congr 1
private theorem repeat_score {V} (xs : List V) (z : V → ℤ) (k : Nat) :
    (((List.replicate k xs).flatten).map z).sum=(k:ℤ)*(xs.map z).sum := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ,add_mul]; ring
private theorem expand_rows {V} (z : V → ℤ) (ts : List (Triple V)) :
    (ts.map (rowScore z)).sum=(ts.length:ℤ)+((ts.flatMap edges).map (pairScore z)).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp [rowScore,ih]; ring
theorem design_energy {V} (vs : List V) (ts : List (Triple V)) (k : Nat)
    (cover : (ts.flatMap edges).Perm (List.replicate k (pairs vs)).flatten) (b : V → Bool) :
    8*((ts.filter (monochrome b)).length:ℤ)=2*(ts.length:ℤ)+(k:ℤ)*((vs.map (spin ∘ b)).sum^2-(vs.length:ℤ)) := by
  let z := spin ∘ b
  have reduce : (ts.map (rowScore z)).sum=4*((ts.filter (monochrome b)).length:ℤ) := by
    clear cover
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      cases ht : monochrome b t <;> simp [z,row_score,ht]; omega
  have z2 : ((vs.map z).map fun x => x^2).sum=(vs.length:ℤ) := by
    clear cover
    induction vs with
    | nil => simp
    | cons v vs ih =>
      have hh : (z v)^2=1 := by cases h : b v <;> simp [z,Function.comp_def,spin,h]
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,hh,ih]; ring
  have e := expand_rows z ts
  rw [(cover.map (pairScore z)).sum_eq,repeat_score,allpairs] at e
  have q := quadratic_identity (vs.map z)
  rw [z2] at q
  change 8*((ts.filter (monochrome b)).length:ℤ)=2*(ts.length:ℤ)+(k:ℤ)*((vs.map z).sum^2-(vs.length:ℤ))
  linear_combination 2*e - 2*reduce + (k:ℤ)*q
end D13.Balanced
