import Base

/-! # §222  [Fable] A LEAN-CERTIFIED UNSATISFIABLE INSTANCE THAT THE POSITIVE SEMIDEFINITE
    RELAXATION CANNOT REFUTE.  §221 showed the semimetric level is dead for every instance and that
    the positive semidefinite level is what revives the certificate.  This section bounds how far
    that revival goes, and the answer is: not all the way.  A Rust search over random linear
    3-uniform instances, exact max-cut by exhaustive enumeration and the Goemans-Williamson value
    by rank-n mean-field ascent with 60 restarts, found the smallest witness at n = 12: the 15
    clauses of sdpW have exact max-cut 28, strictly below the ceiling 2k = 30, so the instance is
    UNSATISFIABLE and sdpW_cut_bound PROVES that in Lean by deciding the bound over all 4096
    assignments; yet its semidefinite value is 30.010741, which is at or ABOVE the ceiling, so the
    test of §218.3a instantiated at the semidefinite bound does not fire.  WHAT IS PROVED HERE:
    sdpW is unsatisfiable, by kernel decision, with no numerics in the proof.  WHAT IS MEASURED AND
    NOT PROVED HERE: the value 30.010741, which is a floating-point optimisation and is recorded as
    a reproducible measurement, not as a theorem; the matter of certifying it by an explicit
    rational feasible point of the semidefinite program is left open and is logged as such.  No n
    below 12 yielded a witness inside the search budget, and the Fano plane of §219 is on the other
    side: its semidefinite value 12.25 is below its ceiling 14, so the Fano plane IS refuted
    semidefinitely while sdpW is not.  CONSEQUENCE for the programme: the remaining gap is not the
    semimetric level, which §221.2 closed, and not the bare positive semidefinite level, which this
    section bounds; it is the level that adds the triangle and hypermetric inequalities ON TOP of
    positive semidefiniteness, which is exactly the top of the hierarchy §P73 proved strict.
    Continues namespace FableF1. -/

def sdpW : Fin 15 → Fin 3 → Fin 12 :=
  ![![0,5,10],![6,5,8],![2,1,4],![9,2,7],![4,7,11],![1,0,6],![3,2,0],![3,6,9],
    ![7,0,8],![8,11,1],![9,8,4],![3,4,5],![10,7,1],![9,10,11],![5,9,1]]

section
set_option maxRecDepth 4000000
set_option maxHeartbeats 3000000

/-- §222.1  The cut functional of §218 never exceeds `28` on `sdpW`, decided over all `4096`
    assignments.  The ceiling is `2k = 30`, so this is a strict refutation. -/
theorem sdpW_cut_bound : ∀ a : Fin 12 → Bool, ∑ t : Fin 15, disPairs sdpW a t ≤ 28 := by decide

end

/-- §222.2  Hence `sdpW` is unsatisfiable, by §218.3a.  Its measured semidefinite value is
    `30.010741`, at or above the ceiling `30`, so the semidefinite instantiation of §218.3a does
    not fire on it: the positive semidefinite relaxation of the cut certificate is INCOMPLETE. -/
theorem sdpW_unsat : ¬ ∃ a, Sol sdpW a := cut_bound_unsat sdpW 28 sdpW_cut_bound (by norm_num)

end FableF1

