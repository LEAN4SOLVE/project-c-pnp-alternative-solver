import Switch
namespace GroupG.Switch

def firstBad (s : State) := core.find? fun c => !c.any (fun (v,b) => s.1.testBit v == b)
def freeD (s : State) := !(s.1 ||| s.2).testBit 3
/-- Replay the literal first-bad-clause tree. The completed guards form a
prefix. The first of the remaining guards may be frozen false, since the
reference loop freezes every earlier child before trying a later child.
Core clauses precede all guard clauses. Unvisited guards are interchangeable. -/
def replay : Nat → State → Nat → Bool → Nat
  | 0,_,_,_ => 1
  | d+1,s,g,blocked =>
    match firstBad s with
    | some c => ((branches s.1 s.2 c).map (fun u => replay d u g blocked)).sum
    | none =>
      if !s.1.testBit 7 then 1 else
      match g with
      | 0 => 1
      | k+1 =>
        (if blocked then 0 else replay d s k false) +
        (if freeD s then replay d (s.1 ||| 8,s.2) (k+1) true else 0)

/-- Check that at every reachable core terminal either the core still has a
bad clause with no viable child, or a frozen-false guard has no viable literal. -/
def sideOK : Nat → State → Bool → Bool
  | 0,_,_ => false
  | f+1,s,b =>
    match firstBad s with
    | some c => (branches s.1 s.2 c).all (fun u => sideOK f u b)
    | none => b && s.1.testBit 7 && !freeD s

theorem side_tables :
    sideOK 9 (1,128) false = true ∧ sideOK 9 (64,129) false = true ∧
    sideOK 9 side true = true := by decide +kernel

theorem replay_side (f : Nat) (s : State) (b : Bool) (h : sideOK f s b = true)
    (g d : Nat) (hg : b=true → 0<g) : replay d s g b = fringe d s := by
  induction f generalizing s d with
  | zero => simp [sideOK] at h
  | succ f ih =>
    cases d with
    | zero => rfl
    | succ d =>
      cases he : firstBad s with
      | none =>
        simp [sideOK,he] at h
        obtain ⟨⟨hb,hz⟩,hd⟩ := h
        have hnext : next s = [] := by change (match firstBad s with | none => [] | some c => branches s.1 s.2 c) = []; rw [he]
        cases g with
        | zero => exact False.elim (by simpa using hg hb)
        | succ g => simp [replay,he,hz,hb,hd,fringe,hnext]
      | some c =>
        have hnext : next s = branches s.1 s.2 c := by
          change (match firstBad s with | none => [] | some c => branches s.1 s.2 c) = _
          rw [he]
        have hall : ∀ u ∈ branches s.1 s.2 c, sideOK f u b = true := by
          simpa [sideOK,he,List.all_eq_true] using h
        simp only [replay,he,fringe,hnext]
        congr 1
        exact List.map_congr_left fun u hu => ih u (hall u hu) d

private theorem atZ : firstBad (128,0) = none := by decide
private theorem atRoot : firstBad (0,0) = some [(7,true),(0,true),(6,true)] := by decide
theorem replay_guards (d g : Nat) : replay d (128,0) g false = guards d g := by
  induction d generalizing g with
  | zero => rfl
  | succ d ih =>
    cases g with
    | zero => simp [replay,atZ,guards]
    | succ g =>
      have sideEq := replay_side 9 side true side_tables.2.2 (g+1) d (by omega)
      change replay (d+1) (128,0) (g+1) false = _
      have hz : (128:Nat).testBit 7 = true := by decide
      have hd : (128:Nat).testBit 3 = false := by decide
      simpa [replay,atZ,guards,freeD,ih,side,hz,hd] using
        congrArg (guards d g + ·) sideEq

theorem replay_root (t k : Nat) : replay (t+k+1) (0,0) t false = emitted t k := by
  have a := replay_side 9 (1,128) false side_tables.1 t (t+k) (by simp)
  have h := replay_side 9 (64,129) false side_tables.2.1 t (t+k) (by simp)
  change replay ((t+k).succ) (0,0) t false = _
  simp only [replay,atRoot]
  change replay (t+k) (128,0) t false + (replay (t+k) (1,128) t false +
    (replay (t+k) (64,129) t false + 0)) = _
  rw [replay_guards,a,h]; simp [emitted,Nat.add_assoc]

theorem exact_switch_bound (t : Nat) :
    replay (t+1) (0,0) t false ≤ 19 ∧ replay (t+2) (0,0) t false ≤ 19 := by
  have h := all_guards_le_19 t
  rw [← replay_root t 0,← replay_root t 1] at h
  exact h
end GroupG.Switch
