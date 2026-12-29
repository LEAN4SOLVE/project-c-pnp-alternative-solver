import Mathlib.Tactic

/-! Audit of the pair used as the gate-16, one-dimensional WL counterexample.
The SAT twin has two blocks sharing the pair `{0,3}`. It therefore fails the
proper-linear class predicate, regardless of its degree and density bounds. -/

namespace ProjectC

abbrev WLBlock := Fin 7 × Fin 7 × Fin 7

def wlFano : List WLBlock :=
  [(0,1,2), (0,3,4), (0,5,6), (1,3,5), (1,4,6), (2,3,6), (2,4,5)]

def wlTwin : List WLBlock :=
  [(0,3,6), (1,5,6), (0,2,3), (1,2,4), (0,4,5), (2,5,6), (1,3,4)]

def wlContains (b : WLBlock) (v : Fin 7) : Bool :=
  b.1 == v || b.2.1 == v || b.2.2 == v

def wlPairCount (es : List WLBlock) (u v : Fin 7) : ℕ :=
  (es.filter (fun b => wlContains b u && wlContains b v)).length

def wlPairLinear (es : List WLBlock) : Bool :=
  (List.ofFn (fun u : Fin 7 =>
    (List.ofFn (fun v : Fin 7 =>
      u == v || decide (wlPairCount es u v ≤ 1))).all id)).all id

theorem wl_fano_is_pair_linear : wlPairLinear wlFano = true := by decide

theorem wl_twin_repeats_pair_zero_three : wlPairCount wlTwin 0 3 = 2 := by decide

theorem wl_twin_is_not_pair_linear : wlPairLinear wlTwin = false := by decide

theorem wl_twin_not_in_strict_class :
    ¬ (wlPairLinear wlTwin = true ∧ 3 * wlTwin.length ≤ 4 * 7) := by
  simp [wl_twin_is_not_pair_linear]

end ProjectC
