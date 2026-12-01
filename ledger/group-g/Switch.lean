import Mathlib.Tactic
namespace GroupG.Switch

/- Variables 0..7 are a,b,c,d,e,f,h,z. Each literal carries its satisfying bit.
The list order is the order of Sonnet's switchcheck, including the pivot order. -/
abbrev Clause := List (Nat × Bool)
def xorRows (v : List Nat) (odd skip : Bool) : List Clause :=
  ((List.range 8).filter fun m =>
    let parity := xor (xor (m.testBit 0) (m.testBit 1)) (m.testBit 2)
    (parity != odd) && !(skip && m == 0)).map fun m =>
      v.zipIdx.map fun (k,i) => (k, !(m.testBit i))
def core : List Clause := xorRows [0,1,2] true true ++ xorRows [0,3,4] false false ++
  xorRows [1,3,5] false false ++ xorRows [2,4,5] false false ++
  [[(7,true),(0,true),(6,true)],[(6,false),(1,true),(2,true)]]
abbrev State := Nat × Nat
def branches (on off : Nat) : Clause → List State
  | [] => []
  | (v,_)::rest =>
    if (on ||| off).testBit v then branches on off rest else
    (on ||| (1 <<< v),off) :: branches on (off ||| (1 <<< v)) rest
def next (s : State) : List State :=
  match core.find? (fun c => !c.any (fun (v,b) => s.1.testBit v == b)) with
  | none => []  -- the frozen false guard is violated on the d-branch
  | some c => branches s.1 s.2 c

/-- Side branches with z frozen false can never reach a core solution.
After choosing d instead of w, z and d are true and w is frozen false.
At any core solution the first blocked guard then has no child. -/
theorem core_terminal : ∀ on ∈ List.range 256,
    core.all (fun c => c.any (fun (v,b) => on.testBit v == b)) =
      (on == 128 || on == 184) := by decide +kernel
theorem root_cases : next (0,0) = [(128,0),(1,128),(64,129)] := by decide
theorem z_core_clear : next (128,0) = [] := by decide

def fringe : Nat → State → Nat
  | 0, _ => 1
  | d+1,s => ((next s).map (fringe d)).sum
def exhausted : Nat → State → Bool
  | 0,_ => false
  | d+1,s => (next s).all (exhausted d)

theorem after_exhaustion (d k : Nat) (s : State) (h : exhausted d s = true) :
    fringe (d+k) s = 0 := by
  induction d generalizing s with
  | zero => simp [exhausted] at h
  | succ d ih =>
    rw [Nat.succ_add,fringe]
    have all := List.all_eq_true.mp h
    have aux : ∀ l : List State, (∀ x ∈ l, exhausted d x = true) →
        (l.map (fringe (d+k))).sum = 0 := by
      intro l; induction l with
      | nil => simp
      | cons x xs tail =>
        intro hl
        simp [ih x (hl x (by simp)),tail (fun y hy => hl y (by simp [hy]))]
    exact aux _ all

def side : State := (136,0)
theorem all_side_trees_end :
    exhausted 8 side = true ∧ exhausted 8 (1,128) = true ∧
    exhausted 8 (64,129) = true := by decide +kernel

/-- After z is set, first bad guard is (¬z,w,d). Taking w advances to the
next guard. Taking d freezes w and enters the finite side tree. -/
def guards : Nat → Nat → Nat
  | 0,_ => 1
  | _+1,0 => 1
  | d+1,t+1 => guards d t + fringe d side

/-- The reference harness visits one level beyond the radius before filtering
reported models. Here the radius is t+k, and one root step has been consumed. -/
def emitted (t k : Nat) :=
  guards (t+k) t + fringe (t+k) (1,128) + fringe (t+k) (64,129)
theorem stationary (t k : Nat) (ht : 8 ≤ t+k) :
    emitted (t+1) k = emitted t k := by
  obtain ⟨hs,ha,hh⟩ := all_side_trees_end
  have z (s : State) (h : exhausted 8 s = true) (d : Nat) (hd : 8 ≤ d) :
      fringe d s = 0 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hd
    exact after_exhaustion 8 j s h
  simp only [emitted,Nat.succ_add,guards]
  rw [z side hs _ ht,z _ ha _ (by omega),z _ hh _ (by omega),
    z _ ha _ ht,z _ hh _ ht]

theorem stable_values (t : Nat) : emitted (8+t) 0 = 15 ∧ emitted (8+t) 1 = 14 := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    change emitted ((8+t)+1) 0 = 15 ∧ emitted ((8+t)+1) 1 = 14
    rw [stationary _ _ (by omega),stationary _ _ (by omega)]; exact ih

theorem all_guards_le_19 (t : Nat) : emitted t 0 ≤ 19 ∧ emitted t 1 ≤ 19 := by
  by_cases ht : 8 ≤ t
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
    obtain ⟨a,b⟩ := stable_values j; omega
  · interval_cases t <;> decide +kernel

theorem nineteen_attained : emitted 4 0 = 19 := by decide +kernel
end GroupG.Switch
