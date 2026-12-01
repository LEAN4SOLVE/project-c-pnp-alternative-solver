import Separator
namespace GroupG.Separator

theorem each_atom_nonneg (i j k : Nat) (hi : 1 ≤ i) (hij : i < j) (hjk : j < k)
    (hk : k ≤ 24) (a b c : Int) (ha : a ∈ signs) (hb : b ∈ signs) (hc : c ∈ signs) :
    0 ≤ atom i j k a b c := by
  have row := all_triples i hi (by omega)
  have hjj := List.all_eq_true.mp row j (List.mem_range.mpr (by omega))
  have hkk := List.all_eq_true.mp hjj k (List.mem_range.mpr (by omega))
  have feasible : validTriple i j k=true := by simpa [hij,hjk] using hkk
  have h1 := List.all_eq_true.mp feasible a ha
  have h2 := List.all_eq_true.mp h1 b hb
  simpa using List.all_eq_true.mp h2 c hc
theorem other_marginals (i j k : Nat) (a b c : Int) :
    atom i j k a 1 c + atom i j k a (-1) c = 2*(6+a*t1 i+c*t1 k+a*c*t2 (i+25*k)) ∧
    atom i j k 1 b c + atom i j k (-1) b c = 2*(6+b*t1 j+c*t1 k+b*c*t2 (j+25*k)) := by
  constructor <;> unfold atom <;> ring
theorem signed_triangle_slack (i j k : Nat) (a b c : Int) :
    atom i j k a b c + atom i j k (-a) (-b) (-c) =
    2*(6+a*b*t2 (i+25*j)+a*c*t2 (i+25*k)+b*c*t2 (j+25*k)) := by
  unfold atom; ring

/-- Every signed metric-triangle inequality on every triple of this exact
24-variable witness, obtained by summing its two antipodal atoms. -/
theorem all_metric_triangles (i j k : Nat) (hi : 1 ≤ i) (hij : i < j) (hjk : j < k)
    (hk : k ≤ 24) (a b c : Int) (ha : a∈signs) (hb : b∈signs) (hc : c∈signs) :
    0 ≤ 6+a*b*t2 (i+25*j)+a*c*t2 (i+25*k)+b*c*t2 (j+25*k) := by
  have neg (x : Int) (h : x∈signs) : -x∈signs := by
    simp [signs] at h ⊢; rcases h with rfl|rfl <;> norm_num
  have p := each_atom_nonneg i j k hi hij hjk hk a b c ha hb hc
  have q := each_atom_nonneg i j k hi hij hjk hk (-a) (-b) (-c) (neg _ ha) (neg _ hb) (neg _ hc)
  linarith [signed_triangle_slack i j k a b c]

theorem base_energy_attains_zero : (clauses.map forbidden).sum=0 := by
  have aux (cs : List (List Int)) (h : ∀ c ∈ cs, forbidden c = 0) :
      (cs.map forbidden).sum=0 := by
    induction cs with
    | nil => rfl
    | cons c cs ih => simp [h c (by simp),ih (fun x hx => h x (by simp [hx]))]
  exact aux clauses zero_energy.2
end GroupG.Separator
