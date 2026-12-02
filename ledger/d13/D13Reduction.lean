import D13Pin
namespace D13
open Pin
inductive Node (V I : Type*) where
  | home (v : V) | occ (i : I) (s : Fin 3) | aux (i : I) (s : Fin 3)
  | gadget (i : I) (s e : Fin 3) (bit : Nat)

def sat {V I} (var : I → Fin 3 → V) (bad : I → Fin 3 → Bool) :=
  ∃ x : V → Bool, ∀ i, ∃ s, x (var i s)≠bad i s
def ends {V I} (var : I → Fin 3 → V) (i : I) (s e : Fin 3) : Node V I × Node V I :=
  if e=0 then (.home (var i s),.occ i s) else if e=1 then (.occ i s,.aux i s) else (.aux i s,.home (var i s))
def expansion {V I} (var : I → Fin 3 → V) (bad : I → Fin 3 → Bool) :=
  ∃ x : Node V I → Bool,
    (∀ i, ∃ s, x (.occ i s)≠bad i s) ∧
    (∀ i s e, let edge := ends var i s e;
      x edge.1=true → x edge.2=false → x (.gadget i s e 12)=false → False) ∧
    ∀ i s e j, j<195 → validAt (fun k => x (.gadget i s e k)) j

theorem triangle_equal (a b c : Bool)
    (ab : a=true → b=false → False) (bc : b=true → c=false → False)
    (ca : c=true → a=false → False) : a=b := by cases a <;> cases b <;> cases c <;> simp_all

def copy {V I} (var : I → Fin 3 → V) (a : V → Bool) : Node V I → Bool
  | .home v => a v
  | .occ i s | .aux i s => a (var i s)
  | .gadget _ _ _ v => pinModel v

theorem expansion_iff {V I} (var : I → Fin 3 → V) (bad : I → Fin 3 → Bool) :
    expansion var bad ↔ sat var bad := by
  constructor
  · rintro ⟨x,raw,links,pins⟩
    refine ⟨fun v => x (.home v),fun i => ?_⟩
    obtain ⟨s,hs⟩ := raw i
    have enforce (e : Fin 3) : x (ends var i s e).1=true → x (ends var i s e).2=false → False :=
      fun a b => links i s e a b (pins_false _ (pins i s e))
    have eq := triangle_equal (x (.home (var i s))) (x (.occ i s)) (x (.aux i s))
      (by simpa [ends] using enforce 0) (by simpa [ends] using enforce 1) (by simpa [ends] using enforce 2)
    exact ⟨s,by change x (.home (var i s))≠bad i s; rw [eq]; exact hs⟩
  · rintro ⟨a,ha⟩
    refine ⟨copy var a,ha,?_,fun _ _ _ j h => pin_exists ⟨j,h⟩⟩
    intro i s e
    cases hbit : a (var i s) <;> fin_cases e <;> simp [ends,copy,hbit]

theorem clause_count (m : Nat) : m+9*m+195*(9*m)=1765*m := by omega

noncomputable section
open Classical
private def miss (P : Prop) : Nat := if P then 0 else 1
private theorem miss_zero {P : Prop} : miss P=0 ↔ P := by simp [miss]
def sourceOK {V I} (var : I → Fin 3 → V) (bad : I → Fin 3 → Bool) (a : V → Bool) (i : I) :=
  ∃ s, a (var i s)≠bad i s
def linkOK {V I} (var : I → Fin 3 → V) (x : Node V I → Bool) (i : I) (s e : Fin 3) :=
  x (ends var i s e).1=true → x (ends var i s e).2=false → x (.gadget i s e 12)=false → False
def blockCost {V I} (var : I → Fin 3 → V) (bad : I → Fin 3 → Bool) (x : Node V I → Bool) (i : I) :=
  miss (∃ s, x (.occ i s)≠bad i s) +
  ∑ s : Fin 3, ∑ e : Fin 3, (miss (linkOK var x i s e) +
    ∑ j : Fin 195, miss (validAt (fun k => x (.gadget i s e k)) j))
theorem projection_cost {V I} (var : I → Fin 3 → V) (bad : I → Fin 3 → Bool) (x : Node V I → Bool) (i : I) :
    (if sourceOK var bad (fun v => x (.home v)) i then 0 else 1) ≤ blockCost var bad x i := by
  split
  · omega
  next fail =>
    by_contra! h
    have he : blockCost var bad x i=0 := by omega
    simp only [blockCost,Nat.add_eq_zero_iff,Finset.sum_eq_zero_iff,Finset.mem_univ,true_implies,miss_zero] at he
    obtain ⟨s,ok⟩ := he.1
    have link (e : Fin 3) : x (ends var i s e).1=true → x (ends var i s e).2=false → False :=
      fun ha hb => (he.2 s e).1 ha hb (pins_false _ (fun j hj => (he.2 s e).2 ⟨j,hj⟩))
    have eq := triangle_equal (x (.home (var i s))) (x (.occ i s)) (x (.aux i s))
      (by simpa [ends] using link 0) (by simpa [ends] using link 1) (by simpa [ends] using link 2)
    exact fail ⟨s,by change x (.home (var i s)) ≠ bad i s; rw [eq]; exact ok⟩
theorem extension_cost {V I} (var : I → Fin 3 → V) (bad : I → Fin 3 → Bool) (a : V → Bool) (i : I) :
    blockCost var bad (copy var a) i = (if sourceOK var bad a i then 0 else 1) := by
  have links (s e : Fin 3) : linkOK var (copy var a) i s e := by
    cases hx : a (var i s) <;> fin_cases e <;> simp [linkOK,ends,copy,hx]
  have pins (s e : Fin 3) (j : Fin 195) : validAt (fun k => copy var a (.gadget i s e k)) j := pin_exists j
  simp only [blockCost,(miss_zero.mpr (links _ _)),(miss_zero.mpr (pins _ _ _)),Finset.sum_const_zero,Nat.add_zero]
  rfl
end
end D13
