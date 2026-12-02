import D13Reduction
namespace D13
inductive Row (I : Type*) where
  | raw (i : I) | link (i : I) (s e : Fin 3) | piece (i : I) (s e : Fin 3) (j : Nat)
def bit (j : Nat) : Fin 3 → Nat := ![j/16,16+j%16,32+(j/16+j%16)%16]
def recoverCell (a b : Nat) :=
  let i := min a b
  let j := max a b
  if j<32 then 16*i+(j-16) else if i<16 then 16*i+((j-32+16-i)%16) else 16*((j-32+16-(i-16))%16)+(i-16)
theorem recover_bits : ∀ j : Fin 195, ∀ a b : Fin 3, a≠b →
    recoverCell (bit j a) (bit j b)=j ∧ bit j a≠bit j b := by decide +kernel
def inRange {I} : Row I → Prop
  | .piece _ _ _ j => j<195
  | _ => True
def scope {V I} (var : I → Fin 3 → V) : Row I → Fin 3 → Node V I
  | .raw i => fun s => .occ i s
  | .link i s e => ![(ends var i s e).1,(ends var i s e).2,.gadget i s e 12]
  | .piece i s e j => fun l => .gadget i s e (bit j l)
def owner {V I} : Node V I → Node V I → Option (Row I)
  | .gadget i s e a,.gadget _ _ _ b => some (.piece i s e (recoverCell a b))
  | .gadget i s e _,_ | _,.gadget i s e _ => some (.link i s e)
  | .occ i _,.occ _ _ => some (.raw i)
  | .home _,.occ i s | .occ i s,.home _ => some (.link i s 0)
  | .occ i s,.aux _ _ | .aux _ _,.occ i s => some (.link i s 1)
  | .home _,.aux i s | .aux i s,.home _ => some (.link i s 2)
  | _,_ => none
theorem recover {V I} (var : I → Fin 3 → V) (r : Row I) (ok : inRange r)
    (a b : Fin 3) (hne : a≠b) :
    owner (scope var r a) (scope var r b)=some r ∧ scope var r a≠scope var r b := by
  cases r with
  | raw i => simp [scope,owner,hne]
  | link i s e => fin_cases e <;> fin_cases a <;> fin_cases b <;> simp_all [scope,owner,ends]
  | piece i s e j =>
    obtain ⟨hr,hn⟩ := recover_bits ⟨j,ok⟩ a b hne
    simp [scope,owner,hr,hn]
theorem pair_linear {V I} (var : I → Fin 3 → V) (r t : Row I) (hr : inRange r) (ht : inRange t)
    (a b c d : Fin 3) (hab : a≠b) (hcd : c≠d)
    (h₁ : scope var r a=scope var t c) (h₂ : scope var r b=scope var t d) : r=t := by
  have h := (recover var r hr a b hab).1
  rw [h₁,h₂,(recover var t ht c d hcd).1] at h
  exact (Option.some.inj h).symm

def slots (k : Fin 4) : Finset (Fin 3) := ![{0,1},{0,2},{1,2},{0,1,2}] k
theorem slot_pair : ∀ k, ∃ a∈slots k, ∃ b∈slots k, a≠b := by decide +kernel
theorem slot_unique : Function.Injective slots := by decide +kernel
abbrev Good (I : Type*) := {r : Row I // inRange r}
noncomputable def coordinate {V I} (v : I → Fin 3 → V) (p : Good I × Fin 4) : Finset (Node V I) := by
  classical exact (slots p.2).image (scope v p.1.val)
theorem coordinate_unique {V I} (v : I → Fin 3 → V) : Function.Injective (coordinate v) := by
  classical
  rintro ⟨⟨r,hr⟩,a⟩ ⟨⟨t,ht⟩,b⟩ eq
  change (slots a).image (scope v r)=(slots b).image (scope v t) at eq
  obtain ⟨i,hi,j,hj,ne⟩ := slot_pair a
  have find (i : Fin 3) (hi : i∈slots a) : ∃ k∈slots b, scope v t k=scope v r i := by
    apply Finset.mem_image.mp; rw [←eq]; exact Finset.mem_image_of_mem _ hi
  obtain ⟨k,_,hk⟩ := find i hi
  obtain ⟨l,_,hl⟩ := find j hj
  have nn : k≠l := by rintro rfl; exact (recover v r hr i j ne).2 (hk.symm.trans hl)
  have rt := pair_linear v r t hr ht i j k l ne nn hk.symm hl.symm
  subst t
  have inj : Function.Injective (scope v r) := by
    intro i j hij; by_contra neq; exact (recover v r hr i j neq).2 hij
  have sets : slots a=slots b := by
    ext i
    constructor
    · intro hi; obtain ⟨k,hk,h⟩ := find i hi; simpa [inj h] using hk
    · intro hi
      have mem : scope v r i∈(slots a).image (scope v r) := eq ▸ Finset.mem_image_of_mem _ hi
      obtain ⟨k,hk,h⟩ := Finset.mem_image.mp mem
      simpa [inj h] using hk
  have ab := slot_unique sets
  subst b; rfl
def varOut {V I} (v : I → Fin 3 → V) (r : Good I) := scope v r.val
def badOut {I} (b : I → Fin 3 → Bool) (r : Good I) : Fin 3 → Bool :=
  match r.val with
  | .raw i => b i
  | .link _ _ _ => ![true,false,false]
  | .piece _ _ _ j => fun l => (Pin.words[j]!).testBit l.val
theorem three : ∀ a b : Fin 3 → Bool, (∃ j, a j≠b j) ↔
    (a 0=b 0 → a 1=b 1 → a 2=b 2 → False) := by decide +kernel
theorem raw_expansion {V I} (v : I → Fin 3 → V) (b : I → Fin 3 → Bool) :
    sat (varOut v) (badOut b) ↔ sat v b := by
  rw [←expansion_iff v b]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨x,fun i => h ⟨.raw i,trivial⟩,fun i s e => (three _ _).mp (h ⟨.link i s e,trivial⟩),
      fun i s e j hj => (three _ _).mp (h ⟨.piece i s e j,hj⟩)⟩
  · rintro ⟨x,raw,links,pins⟩
    refine ⟨x,?_⟩
    rintro ⟨r,ok⟩
    cases r with
    | raw i => exact raw i
    | link i s e => exact (three _ _).mpr (links i s e)
    | piece i s e j => exact (three _ _).mpr (pins i s e j ok)
end D13
