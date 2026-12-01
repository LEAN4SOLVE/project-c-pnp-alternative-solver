import SwitchReplay
namespace GroupG.Switch

theorem restore_missing (a b c h : Bool) (left : (false || a || h)=true)
    (right : ((!h) || b || c)=true) : (a||b||c)=true := by
  revert left right; decide +revert

theorem block_parities_conflict (a b c d e f : Bool)
    (odd : xor (xor a b) c = true) (a0 : xor (xor a d) e=false)
    (b0 : xor (xor b d) f=false) (c0 : xor (xor c e) f=false) : False := by
  revert odd a0 b0 c0; decide +revert

theorem individual_guard_forced (w d : Bool)
    (first : (w||d)=true) (second : (w||(!d))=true) : w=true := by
  revert first second; decide +revert

/-- Count all node visits, including a branch whose first violated clause
has no free literal and therefore emits no leaf. -/
def visits : Nat → State → Nat
  | 0,_ => 1
  | d+1,s => 1+((next s).map (visits d)).sum
theorem visits_stable (f : Nat) (s : State) (h : exhausted f s = true) (k : Nat) :
    visits (f+k) s = visits f s := by
  induction f generalizing s with
  | zero => simp [exhausted] at h
  | succ f ih =>
    rw [Nat.succ_add,visits,visits]
    have hmap : (next s).map (visits (f+k)) = (next s).map (visits f) :=
      List.map_congr_left (fun u hu => ih u (List.all_eq_true.mp h u hu))
    rw [hmap]

def guardVisits : Nat → Nat → Nat
  | 0,_ => 1
  | _+1,0 => 1
  | d+1,t+1 => 1+guardVisits d t+visits d side
def rootVisits (t k : Nat) := 1+guardVisits (t+k) t+visits (t+k) (1,128)+visits (t+k) (64,129)
theorem work_slope (t k : Nat) (h : 8≤t+k) : rootVisits (t+1) k=rootVisits t k+15 := by
  obtain ⟨hs,ha,hh⟩ := all_side_trees_end
  have same (s : State) (hh : exhausted 8 s=true) (n : Nat) (hn : 8≤n) :
      visits n s = visits 8 s := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
    exact visits_stable 8 s hh j
  have v : visits 8 side=14 := by decide +kernel
  simp only [rootVisits,Nat.succ_add,guardVisits]
  rw [same side hs _ h,same _ ha _ (by omega),same _ hh _ (by omega),
    same _ ha _ h,same _ hh _ h,v]; omega

theorem exact_work (t : Nat) : rootVisits (8+t) 0=119+15*t ∧ rootVisits (8+t) 1=132+15*t := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    change rootVisits ((8+t)+1) 0 = _ ∧ rootVisits ((8+t)+1) 1 = _
    rw [work_slope _ _ (by omega),work_slope _ _ (by omega)]; omega

/-- On the successful all-w path, the free d remains an alternative at
every guard. The root has three children, and each guard has two. -/
def successFanouts (t : Nat) := 3 :: List.replicate t 2
theorem branch_decisions (t : Nat) :
    ((successFanouts t).filter (fun n => decide (1<n))).length=t+1 := by
  simp [successFanouts]
end GroupG.Switch
