import Mathlib.Tactic
namespace GroupG.Separator
/- Integer Walsh coefficients, divided by six. Variables are DIMACS 1..24. -/
def t1 (n : Nat) : Int := (if n = 15 then (2) else if n < 15 then (if n = 2 then (-2) else if n < 2 then (if n = 1 then (-2) else if n < 1 then 0 else 0) else (if n = 3 then (-2) else if n < 3 then 0 else 0)) else (if n = 21 then (2) else if n < 21 then (if n = 18 then (2) else if n < 18 then 0 else 0) else 0))
def t2 (n : Nat) : Int := (if n = 407 then (-3) else if n < 407 then (if n = 285 then (-3) else if n < 285 then (if n = 181 then (-3) else if n < 181 then (if n = 129 then (-3) else if n < 129 then (if n = 76 then (-2) else if n < 76 then (if n = 51 then (-2) else if n < 51 then 0 else 0) else (if n = 77 then (-2) else if n < 77 then 0 else 0)) else (if n = 179 then (-3) else if n < 179 then (if n = 155 then (-3) else if n < 155 then 0 else 0) else 0)) else (if n = 233 then (-3) else if n < 233 then (if n = 231 then (-2) else if n < 231 then (if n = 205 then (-2) else if n < 205 then 0 else 0) else 0) else (if n = 284 then (-3) else if n < 284 then (if n = 258 then (-3) else if n < 258 then 0 else 0) else 0))) else (if n = 361 then (-3) else if n < 361 then (if n = 332 then (-3) else if n < 332 then (if n = 309 then (-2) else if n < 309 then (if n = 306 then (-2) else if n < 306 then 0 else 0) else 0) else (if n = 337 then (-2) else if n < 337 then (if n = 335 then (-3) else if n < 335 then 0 else 0) else 0)) else (if n = 376 then (-1) else if n < 376 then (if n = 363 then (-2) else if n < 363 then (if n = 362 then (-2) else if n < 362 then 0 else 0) else 0) else (if n = 378 then (-1) else if n < 378 then (if n = 377 then (-1) else if n < 377 then 0 else 0) else 0)))) else (if n = 526 then (-1) else if n < 526 then (if n = 465 then (-2) else if n < 465 then (if n = 451 then (-1) else if n < 451 then (if n = 439 then (-3) else if n < 439 then (if n = 410 then (-3) else if n < 410 then 0 else 0) else (if n = 441 then (-2) else if n < 441 then 0 else 0)) else (if n = 453 then (-1) else if n < 453 then (if n = 452 then (-1) else if n < 452 then 0 else 0) else 0)) else (if n = 492 then (-2) else if n < 492 then (if n = 491 then (-2) else if n < 491 then (if n = 479 then (-2) else if n < 479 then 0 else 0) else 0) else (if n = 517 then (-3) else if n < 517 then (if n = 511 then (-3) else if n < 511 then 0 else 0) else 0))) else (if n = 569 then (-2) else if n < 569 then (if n = 540 then (-2) else if n < 540 then (if n = 528 then (-1) else if n < 528 then (if n = 527 then (-1) else if n < 527 then 0 else 0) else 0) else (if n = 554 then (-2) else if n < 554 then (if n = 543 then (-2) else if n < 543 then 0 else 0) else 0)) else (if n = 583 then (-2) else if n < 583 then (if n = 580 then (-2) else if n < 580 then (if n = 570 then (-2) else if n < 570 then 0 else 0) else 0) else (if n = 597 then (-2) else if n < 597 then (if n = 595 then (-2) else if n < 595 then 0 else 0) else 0)))))
def t3 (n : Nat) : Int := (if n = 12341 then (-6) else if n < 12341 then (if n = 9712 then (-6) else if n < 9712 then (if n = 5778 then (6) else if n < 5778 then (if n = 5127 then (6) else if n < 5127 then (if n = 1926 then (6) else if n < 1926 then 0 else 0) else 0) else (if n = 7728 then (6) else if n < 7728 then (if n = 7653 then (6) else if n < 7653 then 0 else 0) else 0)) else (if n = 11691 then (-6) else if n < 11691 then (if n = 9738 then (-6) else if n < 9738 then (if n = 9737 then (-6) else if n < 9737 then 0 else 0) else 0) else (if n = 11976 then (6) else if n < 11976 then 0 else 0))) else (if n = 14295 then (-6) else if n < 14295 then (if n = 13851 then (6) else if n < 13851 then (if n = 13590 then (-6) else if n < 13590 then (if n = 12342 then (-6) else if n < 12342 then 0 else 0) else 0) else (if n = 14226 then (6) else if n < 14226 then 0 else 0)) else (if n = 14920 then (-6) else if n < 14920 then (if n = 14577 then (6) else if n < 14577 then (if n = 14502 then (6) else if n < 14502 then 0 else 0) else 0) else (if n = 14946 then (-6) else if n < 14946 then 0 else 0))))

def atom (i j k : Nat) (a b c : Int) : Int :=
  6+a*t1 i+b*t1 j+c*t1 k+a*b*t2 (i+25*j)+a*c*t2 (i+25*k)+b*c*t2 (j+25*k)+a*b*c*t3 (i+25*j+625*k)
def signs : List Int := [-1,1]
def validTriple (i j k : Nat) : Bool :=
  signs.all fun a => signs.all fun b => signs.all fun c => decide (0 ≤ atom i j k a b c)
def rowOK (i : Nat) : Bool :=
  (List.range 25).all fun j => (List.range 25).all fun k => !(decide (i<j ∧ j<k)) || validTriple i j k
/-- All eight numerators sum to 48, and marginalizing the last spin
recovers a quantity depending only on the shared pair. The Walsh formula
is symmetric under reindexing its named singleton and pair coefficients. -/
theorem marginal (i j k : Nat) (a b : Int) :
  atom i j k a b 1+atom i j k a b (-1) = 2*(6+a*t1 i+b*t1 j+a*b*t2 (i+25*j)) := by
  unfold atom; ring
theorem mass (i j k : Nat) :
  (signs.flatMap fun a => signs.flatMap fun b => signs.map fun c => atom i j k a b c).sum = 48 := by
  simp [signs,atom]; ring
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem row1 : rowOK 1 = true := by decide +kernel
private theorem row2 : rowOK 2 = true := by decide +kernel
private theorem row3 : rowOK 3 = true := by decide +kernel
private theorem row4 : rowOK 4 = true := by decide +kernel
private theorem row5 : rowOK 5 = true := by decide +kernel
private theorem row6 : rowOK 6 = true := by decide +kernel
private theorem row7 : rowOK 7 = true := by decide +kernel
private theorem row8 : rowOK 8 = true := by decide +kernel
private theorem row9 : rowOK 9 = true := by decide +kernel
private theorem row10 : rowOK 10 = true := by decide +kernel
private theorem row11 : rowOK 11 = true := by decide +kernel
private theorem row12 : rowOK 12 = true := by decide +kernel
private theorem row13 : rowOK 13 = true := by decide +kernel
private theorem row14 : rowOK 14 = true := by decide +kernel
private theorem row15 : rowOK 15 = true := by decide +kernel
private theorem row16 : rowOK 16 = true := by decide +kernel
private theorem row17 : rowOK 17 = true := by decide +kernel
private theorem row18 : rowOK 18 = true := by decide +kernel
private theorem row19 : rowOK 19 = true := by decide +kernel
private theorem row20 : rowOK 20 = true := by decide +kernel
private theorem row21 : rowOK 21 = true := by decide +kernel
private theorem row22 : rowOK 22 = true := by decide +kernel
private theorem row23 : rowOK 23 = true := by decide +kernel
private theorem row24 : rowOK 24 = true := by decide +kernel
theorem all_triples (i : Nat) (h1 : 1 ≤ i) (h2 : i ≤ 24) : rowOK i = true := by
  interval_cases i
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
def clauses : List (List Int) := [[-24,-3,-2],[-24,-3,-1],[-24,-2,-1],[-24,15,18],[-24,15,21],[-24,18,21],[-23,-22,-21],[-23,-22,-20],[-23,-21,-20],[-22,-21,-20],[-19,-18,-17],[-19,-18,-16],[-19,-17,-16],[-18,-17,-16],[-15,-14,-13],[-15,-14,-12],[-15,-13,-12],[-14,-13,-12],[-11,-10,-9],[-11,-10,-8],[-11,-9,-8],[-10,-9,-8],[-7,-6,-5],[-7,-6,-4],[-7,-5,-4],[-6,-5,-4],[-3,-2,24],[-3,-1,24],[-2,-1,24],[1,4,19],[1,4,22],[1,19,22],[2,5,8],[2,5,23],[2,8,23],[3,6,9],[3,6,12],[3,9,12],[4,19,22],[5,8,23],[6,9,12],[7,10,13],[7,10,16],[7,13,16],[10,13,16],[11,14,17],[11,14,20],[11,17,20],[14,17,20],[15,18,24],[15,21,24],[18,21,24]]

def ordered (i j k : Int) : Int := atom i.natAbs j.natAbs k.natAbs
  (if i > 0 then -1 else 1) (if j > 0 then -1 else 1) (if k > 0 then -1 else 1)
def forbidden (cl : List Int) : Int :=
  match cl with
  | [x,y,z] =>
    let (a,b) := if x.natAbs ≤ y.natAbs then (x,y) else (y,x)
    if z.natAbs ≤ a.natAbs then ordered z a b else
      if z.natAbs ≤ b.natAbs then ordered a z b else ordered a b z
  | _ => 99
theorem zero_energy : clauses.length = 52 ∧ ∀ cl ∈ clauses, forbidden cl = 0 := by decide +kernel
def clauseOK (m : Nat) (c : List Int) := c.any fun i => m.testBit (i.natAbs-1) == decide (0 < i)

def rows : List (List Int) := [[-23,-22,-21,-20],[-19,-18,-17,-16],[-15,-14,-13,-12],[-11,-10,-9,-8],[-7,-6,-5,-4],[-3,-2,-1],[1,4,19,22],[2,5,8,23],[3,6,9,12],[7,10,13,16],[11,14,17,20],[15,18,21]]
def deletionModels : List Nat := [8035601,5229105,6487201,2287516,2319226,3321367,1772244,1892705,4416201,6710578,6474380,6402346]

def survives (row : List Int) (c : List Int) : Bool := !(c.all (fun l => l.natAbs == 24 || row.contains l))
theorem deletion_check :
    rows.length = 12 ∧ deletionModels.length = 12 ∧
    (rows.zip deletionModels).all (fun (row,m) =>
      let rest := clauses.filter (survives row)
      (rest.length == (if row.length == 4 then 48 else 46)) && rest.all (clauseOK m)) = true := by decide +kernel
end GroupG.Separator
