import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! The centre is all false in flip coordinates. Negating the input literals at
the true bits of an arbitrary centre gives the same representation. A cube's
cheapest completion is its set of mandatory flips. -/
namespace RadiusLift

variable {V : Type} [DecidableEq V]

structure Cube (V : Type) where
  on : Finset V
  off : Finset V
deriving DecidableEq

def Fits (q : Cube V) (x : Finset V) := q.on ⊆ x ∧ ∀ i ∈ q.off, i ∉ x

structure Clause (V : Type) where
  pos : List V
  neg : List V

def good (c : Clause V) (x : Finset V) : Bool :=
  c.pos.any (fun i => decide (i ∈ x)) || c.neg.any (fun i => decide (i ∉ x))

/-- The child with the first true positive literal owns that assignment. -/
def children (q : Cube V) : List V → List (Cube V)
  | [] => []
  | v::vs => if v ∈ q.on then [q] else if v ∈ q.off then children q vs else
      {q with on := insert v q.on} :: children {q with off := insert v q.off} vs

theorem child_count (q : Cube V) (vs : List V) : (children q vs).length ≤ vs.length := by
  induction vs generalizing q with
  | nil => simp [children]
  | cons v vs ih =>
    simp only [children]
    split
    · simp
    · split
      · exact (ih q).trans (by simp)
      · simpa using ih {q with off := insert v q.off}

theorem split_covers (q : Cube V) (vs : List V) (x : Finset V) (fit : Fits q x)
    (active : ∃ i ∈ vs, i ∈ x) : ∃ l ∈ children q vs, Fits l x := by
  induction vs generalizing q with
  | nil => simp at active
  | cons v vs ih =>
    simp only [children]
    split
    · exact ⟨q,by simp,fit⟩
    · rename_i freeOn
      split
      · rename_i fixedOff
        apply ih q fit
        obtain ⟨i,hi,hx⟩ := active
        exact ⟨i,(List.mem_cons.mp hi).resolve_left (fun e => fit.2 v fixedOff (e ▸ hx)),hx⟩
      · by_cases hv : v ∈ x
        · exact ⟨_,List.mem_cons_self ..,Finset.insert_subset hv fit.1,fit.2⟩
        · have next : Fits {q with off := insert v q.off} x := by
            refine ⟨fit.1, fun i hi => ?_⟩
            rcases Finset.mem_insert.mp hi with rfl | hi
            · exact hv
            · exact fit.2 i hi
          obtain ⟨i,hi,hx⟩ := active
          have tail : i ∈ vs := (List.mem_cons.mp hi).resolve_left (fun e => hv (e ▸ hx))
          obtain ⟨l,hl,hfit⟩ := ih _ next ⟨i,tail,hx⟩
          exact ⟨l,List.mem_cons_of_mem _ hl,hfit⟩

theorem child_step (q : Cube V) (vs : List V) (fresh : ∀ i ∈ vs, i ∉ q.on)
    (l : Cube V) (hl : l ∈ children q vs) : l.on.card = q.on.card+1 := by
  induction vs generalizing q with
  | nil => simp [children] at hl
  | cons v vs ih =>
    have hv := fresh v (by simp)
    simp only [children, hv, ↓reduceIte] at hl
    split at hl
    · exact ih _ (fun i hi => fresh i (by simp [hi])) hl
    · rcases List.mem_cons.mp hl with rfl | hl
      · exact Finset.card_insert_of_notMem hv
      · exact ih {q with off := insert v q.off} (fun i hi => fresh i (by simp [hi])) hl

def bad (F : List (Clause V)) (x : Finset V) := F.find? (fun c => !(good c x))
def Model (F : List (Clause V)) (x : Finset V) := ∀ c ∈ F, good c x = true

theorem no_bad (F : List (Clause V)) (x : Finset V) : bad F x = none ↔ Model F x := by
  simp [bad,List.find?_eq_none,Model]

def leaves (F : List (Clause V)) : Nat → Cube V → List (Cube V)
  | 0,q => [q]
  | d+1,q => match bad F q.on with
    | none => [q]
    | some c => (children q c.pos).flatMap (leaves F d)

theorem covers (F : List (Clause V)) (d : Nat) (q : Cube V) (x : Finset V)
    (hx : Model F x) (fit : Fits q x) : ∃ l ∈ leaves F d q, Fits l x := by
  induction d generalizing q with
  | zero => exact ⟨q,by simp [leaves],fit⟩
  | succ d ih =>
    cases h : bad F q.on with
    | none => exact ⟨q,by simp [leaves,h],fit⟩
    | some c =>
      have mem : c ∈ F := List.mem_of_find?_eq_some h
      have rejected : good c q.on = false := by simpa [bad] using List.find?_some h
      have sat := hx c mem
      simp [good] at sat rejected
      obtain ⟨child,hchild,hfit⟩ := split_covers q c.pos x fit (by
        rcases sat with pos | ⟨i,hi,ho⟩
        · exact pos
        · exact False.elim (ho (fit.1 (rejected.2 i hi))))
      obtain ⟨l,hl,hf⟩ := ih child hfit
      exact ⟨l,by simpa [leaves,h] using List.mem_flatMap.mpr ⟨child,hchild,hl⟩,hf⟩

theorem terminal_price (F : List (Clause V)) (d : Nat) (q l : Cube V)
    (hl : l ∈ leaves F d q) : Model F l.on ∨ l.on.card = q.on.card+d := by
  induction d generalizing q with
  | zero => have eq : l=q := by simpa [leaves] using hl
            simp [eq]
  | succ d ih =>
    cases h : bad F q.on with
    | none =>
      have eq : l=q := by simpa [leaves,h] using hl
      exact Or.inl (eq ▸ (no_bad F q.on).1 h)
    | some c =>
      have rejected : good c q.on = false := by simpa [bad] using List.find?_some h
      simp [good] at rejected
      simp only [leaves,h,List.mem_flatMap] at hl
      obtain ⟨child,hc,hl⟩ := hl
      rcases ih child hl with hs | price
      · exact Or.inl hs
      · have step := child_step q c.pos rejected.1 child hc
        exact Or.inr (by omega)

def root (V : Type) : Cube V := ⟨∅,∅⟩

theorem cutoff_exact (F : List (Clause V)) (R b : Nat) (hb : b ≤ R) :
    (∃ l ∈ leaves F (R+1) (root V), l.on.card ≤ b) ↔
    (∃ x : Finset V, Model F x ∧ x.card ≤ b) := by
  constructor
  · rintro ⟨l,hl,hp⟩
    refine ⟨l.on,?_,hp⟩
    rcases terminal_price F (R+1) (root V) l hl with hs | eq
    · exact hs
    · simp [root] at eq
      omega
  · rintro ⟨x,hx,hp⟩
    obtain ⟨l,hl,hfit⟩ := covers F (R+1) (root V) x hx (by simp [root,Fits])
    exact ⟨l,hl,(Finset.card_le_card hfit.1).trans hp⟩

theorem leaf_count (F : List (Clause V)) (width : ∀ c ∈ F, c.pos.length ≤ 3)
    (d : Nat) (q : Cube V) : (leaves F d q).length ≤ 3^d := by
  induction d generalizing q with
  | zero => simp [leaves]
  | succ d ih =>
    cases h : bad F q.on with
    | none =>
      simp only [leaves,h,List.length_singleton]
      have positive : 0 < (3:Nat)^(d+1) := pow_pos (by decide) _
      omega
    | some c =>
      have size := (child_count q c.pos).trans (width c (List.mem_of_find?_eq_some h))
      have bound (cs : List (Cube V)) :
          (cs.flatMap (leaves F d)).length ≤ cs.length * 3^d := by
        induction cs with
        | nil => simp
        | cons a cs it =>
          simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
          simpa [Nat.add_comm] using Nat.add_le_add (ih a) it
      simp only [leaves,h]
      calc _ ≤ _ := bound _
           _ ≤ 3 * 3^d := Nat.mul_le_mul_right _ size
           _ = _ := by rw [Nat.pow_succ,Nat.mul_comm]

/-- The LP has one nonnegative variable per terminal region; the objective
uses that region's least Hamming cost. The formulation may be infeasible
when the search eliminates all leaves. -/
def FracBudget (Q : Finset (Cube V)) (b : Nat) : Prop :=
  ∃ mass : Cube V → ℝ, (∀ q ∈ Q, 0 ≤ mass q) ∧
    ∑ q ∈ Q, mass q = 1 ∧ ∑ q ∈ Q, mass q * q.on.card ≤ b

theorem simplex_price (Q : Finset (Cube V)) (b : Nat) :
    FracBudget Q b ↔ ∃ q ∈ Q, q.on.card ≤ b := by
  classical
  constructor
  · rintro ⟨mass,nonneg,unit,cost⟩
    by_contra! h
    have lower : ∑ q ∈ Q, mass q * ((b:ℝ)+1) ≤ ∑ q ∈ Q, mass q * q.on.card := by
      apply Finset.sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_left _ (nonneg q hq)
      exact_mod_cast (Nat.succ_le_of_lt (h q hq))
    rw [← Finset.sum_mul,unit,one_mul] at lower
    linarith
  · rintro ⟨q,hq,price⟩
    refine ⟨fun l => if l=q then 1 else 0, ?_, ?_, ?_⟩
    · intro l _; by_cases eq : l=q <;> simp [eq]
    · simp [hq]
    · simp [ite_mul,hq,price]

theorem lp_cutoff_exact (F : List (Clause V)) (R b : Nat) (hb : b ≤ R) :
    FracBudget (leaves F (R+1) (root V)).toFinset b ↔
      ∃ x : Finset V, Model F x ∧ x.card ≤ b := by
  rw [simplex_price, ← cutoff_exact F R b hb]
  simp

#print axioms lp_cutoff_exact
#print axioms cutoff_exact
#print axioms leaf_count
end RadiusLift
