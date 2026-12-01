import SeparatorGap
namespace GroupG.ActualHall
open GroupG.Separator
set_option linter.unusedSimpArgs false
def bit (x : Nat → Bool) (i : Nat) : Int := if x i then 1 else 0
def violation (x : Nat → Bool) (c : List Int) : Int :=
  if c.any (fun i => x i.natAbs == decide (0 < i)) then 0 else 1
def v (x : Nat → Bool) (j : Nat) := violation x clauses[j]!
def energy (x : Nat → Bool) := (clauses.map (violation x)).sum

private theorem h0 (x : Nat → Bool) : 2 ≤ (1-bit x 23)+(1-bit x 22)+(1-bit x 21)+(1-bit x 20)+v x 6+v x 7+v x 8+v x 9 := by
  have e6 : v x 6 = (if (!(x 23)) || (!(x 22)) || (!(x 21)) then (0:Int) else 1) := by
    change violation x [-23, -22, -21] = _
    simp [violation,or_assoc]
  have e7 : v x 7 = (if (!(x 23)) || (!(x 22)) || (!(x 20)) then (0:Int) else 1) := by
    change violation x [-23, -22, -20] = _
    simp [violation,or_assoc]
  have e8 : v x 8 = (if (!(x 23)) || (!(x 21)) || (!(x 20)) then (0:Int) else 1) := by
    change violation x [-23, -21, -20] = _
    simp [violation,or_assoc]
  have e9 : v x 9 = (if (!(x 22)) || (!(x 21)) || (!(x 20)) then (0:Int) else 1) := by
    change violation x [-22, -21, -20] = _
    simp [violation,or_assoc]
  rw [e6,e7,e8,e9]
  cases a20 : x 20 <;> cases a21 : x 21 <;> cases a22 : x 22 <;> cases a23 : x 23 <;> simp [bit,a20,a21,a22,a23]
private theorem h1 (x : Nat → Bool) : 2 ≤ (1-bit x 19)+(1-bit x 18)+(1-bit x 17)+(1-bit x 16)+v x 10+v x 11+v x 12+v x 13 := by
  have e10 : v x 10 = (if (!(x 19)) || (!(x 18)) || (!(x 17)) then (0:Int) else 1) := by
    change violation x [-19, -18, -17] = _
    simp [violation,or_assoc]
  have e11 : v x 11 = (if (!(x 19)) || (!(x 18)) || (!(x 16)) then (0:Int) else 1) := by
    change violation x [-19, -18, -16] = _
    simp [violation,or_assoc]
  have e12 : v x 12 = (if (!(x 19)) || (!(x 17)) || (!(x 16)) then (0:Int) else 1) := by
    change violation x [-19, -17, -16] = _
    simp [violation,or_assoc]
  have e13 : v x 13 = (if (!(x 18)) || (!(x 17)) || (!(x 16)) then (0:Int) else 1) := by
    change violation x [-18, -17, -16] = _
    simp [violation,or_assoc]
  rw [e10,e11,e12,e13]
  cases a16 : x 16 <;> cases a17 : x 17 <;> cases a18 : x 18 <;> cases a19 : x 19 <;> simp [bit,a16,a17,a18,a19]
private theorem h2 (x : Nat → Bool) : 2 ≤ (1-bit x 15)+(1-bit x 14)+(1-bit x 13)+(1-bit x 12)+v x 14+v x 15+v x 16+v x 17 := by
  have e14 : v x 14 = (if (!(x 15)) || (!(x 14)) || (!(x 13)) then (0:Int) else 1) := by
    change violation x [-15, -14, -13] = _
    simp [violation,or_assoc]
  have e15 : v x 15 = (if (!(x 15)) || (!(x 14)) || (!(x 12)) then (0:Int) else 1) := by
    change violation x [-15, -14, -12] = _
    simp [violation,or_assoc]
  have e16 : v x 16 = (if (!(x 15)) || (!(x 13)) || (!(x 12)) then (0:Int) else 1) := by
    change violation x [-15, -13, -12] = _
    simp [violation,or_assoc]
  have e17 : v x 17 = (if (!(x 14)) || (!(x 13)) || (!(x 12)) then (0:Int) else 1) := by
    change violation x [-14, -13, -12] = _
    simp [violation,or_assoc]
  rw [e14,e15,e16,e17]
  cases a12 : x 12 <;> cases a13 : x 13 <;> cases a14 : x 14 <;> cases a15 : x 15 <;> simp [bit,a12,a13,a14,a15]
private theorem h3 (x : Nat → Bool) : 2 ≤ (1-bit x 11)+(1-bit x 10)+(1-bit x 9)+(1-bit x 8)+v x 18+v x 19+v x 20+v x 21 := by
  have e18 : v x 18 = (if (!(x 11)) || (!(x 10)) || (!(x 9)) then (0:Int) else 1) := by
    change violation x [-11, -10, -9] = _
    simp [violation,or_assoc]
  have e19 : v x 19 = (if (!(x 11)) || (!(x 10)) || (!(x 8)) then (0:Int) else 1) := by
    change violation x [-11, -10, -8] = _
    simp [violation,or_assoc]
  have e20 : v x 20 = (if (!(x 11)) || (!(x 9)) || (!(x 8)) then (0:Int) else 1) := by
    change violation x [-11, -9, -8] = _
    simp [violation,or_assoc]
  have e21 : v x 21 = (if (!(x 10)) || (!(x 9)) || (!(x 8)) then (0:Int) else 1) := by
    change violation x [-10, -9, -8] = _
    simp [violation,or_assoc]
  rw [e18,e19,e20,e21]
  cases a8 : x 8 <;> cases a9 : x 9 <;> cases a10 : x 10 <;> cases a11 : x 11 <;> simp [bit,a8,a9,a10,a11]
private theorem h4 (x : Nat → Bool) : 2 ≤ (1-bit x 7)+(1-bit x 6)+(1-bit x 5)+(1-bit x 4)+v x 22+v x 23+v x 24+v x 25 := by
  have e22 : v x 22 = (if (!(x 7)) || (!(x 6)) || (!(x 5)) then (0:Int) else 1) := by
    change violation x [-7, -6, -5] = _
    simp [violation,or_assoc]
  have e23 : v x 23 = (if (!(x 7)) || (!(x 6)) || (!(x 4)) then (0:Int) else 1) := by
    change violation x [-7, -6, -4] = _
    simp [violation,or_assoc]
  have e24 : v x 24 = (if (!(x 7)) || (!(x 5)) || (!(x 4)) then (0:Int) else 1) := by
    change violation x [-7, -5, -4] = _
    simp [violation,or_assoc]
  have e25 : v x 25 = (if (!(x 6)) || (!(x 5)) || (!(x 4)) then (0:Int) else 1) := by
    change violation x [-6, -5, -4] = _
    simp [violation,or_assoc]
  rw [e22,e23,e24,e25]
  cases a4 : x 4 <;> cases a5 : x 5 <;> cases a6 : x 6 <;> cases a7 : x 7 <;> simp [bit,a4,a5,a6,a7]
private theorem h5 (x : Nat → Bool) : 2 ≤ (1-bit x 3)+(1-bit x 2)+(1-bit x 1)+v x 0+v x 1+v x 2+v x 26+v x 27+v x 28 := by
  have e0 : v x 0 = (if (!(x 24)) || (!(x 3)) || (!(x 2)) then (0:Int) else 1) := by
    change violation x [-24, -3, -2] = _
    simp [violation,or_assoc]
  have e1 : v x 1 = (if (!(x 24)) || (!(x 3)) || (!(x 1)) then (0:Int) else 1) := by
    change violation x [-24, -3, -1] = _
    simp [violation,or_assoc]
  have e2 : v x 2 = (if (!(x 24)) || (!(x 2)) || (!(x 1)) then (0:Int) else 1) := by
    change violation x [-24, -2, -1] = _
    simp [violation,or_assoc]
  have e26 : v x 26 = (if (!(x 3)) || (!(x 2)) || (x 24) then (0:Int) else 1) := by
    change violation x [-3, -2, 24] = _
    simp [violation,or_assoc]
  have e27 : v x 27 = (if (!(x 3)) || (!(x 1)) || (x 24) then (0:Int) else 1) := by
    change violation x [-3, -1, 24] = _
    simp [violation,or_assoc]
  have e28 : v x 28 = (if (!(x 2)) || (!(x 1)) || (x 24) then (0:Int) else 1) := by
    change violation x [-2, -1, 24] = _
    simp [violation,or_assoc]
  rw [e0,e1,e2,e26,e27,e28]
  cases a1 : x 1 <;> cases a2 : x 2 <;> cases a3 : x 3 <;> cases a24 : x 24 <;> simp [bit,a1,a2,a3,a24]
private theorem h6 (x : Nat → Bool) : 2 ≤ (bit x 1)+(bit x 4)+(bit x 19)+(bit x 22)+v x 29+v x 30+v x 31+v x 38 := by
  have e29 : v x 29 = (if (x 1) || (x 4) || (x 19) then (0:Int) else 1) := by
    change violation x [1, 4, 19] = _
    simp [violation,or_assoc]
  have e30 : v x 30 = (if (x 1) || (x 4) || (x 22) then (0:Int) else 1) := by
    change violation x [1, 4, 22] = _
    simp [violation,or_assoc]
  have e31 : v x 31 = (if (x 1) || (x 19) || (x 22) then (0:Int) else 1) := by
    change violation x [1, 19, 22] = _
    simp [violation,or_assoc]
  have e38 : v x 38 = (if (x 4) || (x 19) || (x 22) then (0:Int) else 1) := by
    change violation x [4, 19, 22] = _
    simp [violation,or_assoc]
  rw [e29,e30,e31,e38]
  cases a1 : x 1 <;> cases a4 : x 4 <;> cases a19 : x 19 <;> cases a22 : x 22 <;> simp [bit,a1,a4,a19,a22]
private theorem h7 (x : Nat → Bool) : 2 ≤ (bit x 2)+(bit x 5)+(bit x 8)+(bit x 23)+v x 32+v x 33+v x 34+v x 39 := by
  have e32 : v x 32 = (if (x 2) || (x 5) || (x 8) then (0:Int) else 1) := by
    change violation x [2, 5, 8] = _
    simp [violation,or_assoc]
  have e33 : v x 33 = (if (x 2) || (x 5) || (x 23) then (0:Int) else 1) := by
    change violation x [2, 5, 23] = _
    simp [violation,or_assoc]
  have e34 : v x 34 = (if (x 2) || (x 8) || (x 23) then (0:Int) else 1) := by
    change violation x [2, 8, 23] = _
    simp [violation,or_assoc]
  have e39 : v x 39 = (if (x 5) || (x 8) || (x 23) then (0:Int) else 1) := by
    change violation x [5, 8, 23] = _
    simp [violation,or_assoc]
  rw [e32,e33,e34,e39]
  cases a2 : x 2 <;> cases a5 : x 5 <;> cases a8 : x 8 <;> cases a23 : x 23 <;> simp [bit,a2,a5,a8,a23]
private theorem h8 (x : Nat → Bool) : 2 ≤ (bit x 3)+(bit x 6)+(bit x 9)+(bit x 12)+v x 35+v x 36+v x 37+v x 40 := by
  have e35 : v x 35 = (if (x 3) || (x 6) || (x 9) then (0:Int) else 1) := by
    change violation x [3, 6, 9] = _
    simp [violation,or_assoc]
  have e36 : v x 36 = (if (x 3) || (x 6) || (x 12) then (0:Int) else 1) := by
    change violation x [3, 6, 12] = _
    simp [violation,or_assoc]
  have e37 : v x 37 = (if (x 3) || (x 9) || (x 12) then (0:Int) else 1) := by
    change violation x [3, 9, 12] = _
    simp [violation,or_assoc]
  have e40 : v x 40 = (if (x 6) || (x 9) || (x 12) then (0:Int) else 1) := by
    change violation x [6, 9, 12] = _
    simp [violation,or_assoc]
  rw [e35,e36,e37,e40]
  cases a3 : x 3 <;> cases a6 : x 6 <;> cases a9 : x 9 <;> cases a12 : x 12 <;> simp [bit,a3,a6,a9,a12]
private theorem h9 (x : Nat → Bool) : 2 ≤ (bit x 7)+(bit x 10)+(bit x 13)+(bit x 16)+v x 41+v x 42+v x 43+v x 44 := by
  have e41 : v x 41 = (if (x 7) || (x 10) || (x 13) then (0:Int) else 1) := by
    change violation x [7, 10, 13] = _
    simp [violation,or_assoc]
  have e42 : v x 42 = (if (x 7) || (x 10) || (x 16) then (0:Int) else 1) := by
    change violation x [7, 10, 16] = _
    simp [violation,or_assoc]
  have e43 : v x 43 = (if (x 7) || (x 13) || (x 16) then (0:Int) else 1) := by
    change violation x [7, 13, 16] = _
    simp [violation,or_assoc]
  have e44 : v x 44 = (if (x 10) || (x 13) || (x 16) then (0:Int) else 1) := by
    change violation x [10, 13, 16] = _
    simp [violation,or_assoc]
  rw [e41,e42,e43,e44]
  cases a7 : x 7 <;> cases a10 : x 10 <;> cases a13 : x 13 <;> cases a16 : x 16 <;> simp [bit,a7,a10,a13,a16]
private theorem h10 (x : Nat → Bool) : 2 ≤ (bit x 11)+(bit x 14)+(bit x 17)+(bit x 20)+v x 45+v x 46+v x 47+v x 48 := by
  have e45 : v x 45 = (if (x 11) || (x 14) || (x 17) then (0:Int) else 1) := by
    change violation x [11, 14, 17] = _
    simp [violation,or_assoc]
  have e46 : v x 46 = (if (x 11) || (x 14) || (x 20) then (0:Int) else 1) := by
    change violation x [11, 14, 20] = _
    simp [violation,or_assoc]
  have e47 : v x 47 = (if (x 11) || (x 17) || (x 20) then (0:Int) else 1) := by
    change violation x [11, 17, 20] = _
    simp [violation,or_assoc]
  have e48 : v x 48 = (if (x 14) || (x 17) || (x 20) then (0:Int) else 1) := by
    change violation x [14, 17, 20] = _
    simp [violation,or_assoc]
  rw [e45,e46,e47,e48]
  cases a11 : x 11 <;> cases a14 : x 14 <;> cases a17 : x 17 <;> cases a20 : x 20 <;> simp [bit,a11,a14,a17,a20]
private theorem h11 (x : Nat → Bool) : 2 ≤ (bit x 15)+(bit x 18)+(bit x 21)+v x 3+v x 4+v x 5+v x 49+v x 50+v x 51 := by
  have e3 : v x 3 = (if (!(x 24)) || (x 15) || (x 18) then (0:Int) else 1) := by
    change violation x [-24, 15, 18] = _
    simp [violation,or_assoc]
  have e4 : v x 4 = (if (!(x 24)) || (x 15) || (x 21) then (0:Int) else 1) := by
    change violation x [-24, 15, 21] = _
    simp [violation,or_assoc]
  have e5 : v x 5 = (if (!(x 24)) || (x 18) || (x 21) then (0:Int) else 1) := by
    change violation x [-24, 18, 21] = _
    simp [violation,or_assoc]
  have e49 : v x 49 = (if (x 15) || (x 18) || (x 24) then (0:Int) else 1) := by
    change violation x [15, 18, 24] = _
    simp [violation,or_assoc]
  have e50 : v x 50 = (if (x 15) || (x 21) || (x 24) then (0:Int) else 1) := by
    change violation x [15, 21, 24] = _
    simp [violation,or_assoc]
  have e51 : v x 51 = (if (x 18) || (x 21) || (x 24) then (0:Int) else 1) := by
    change violation x [18, 21, 24] = _
    simp [violation,or_assoc]
  rw [e3,e4,e5,e49,e50,e51]
  cases a15 : x 15 <;> cases a18 : x 18 <;> cases a21 : x 21 <;> cases a24 : x 24 <;> simp [bit,a15,a18,a21,a24]
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
private theorem expand_energy (x : Nat → Bool) : energy x = v x 0+(v x 1+(v x 2+(v x 3+(v x 4+(v x 5+(v x 6+(v x 7+(v x 8+(v x 9+(v x 10+(v x 11+(v x 12+(v x 13+(v x 14+(v x 15+(v x 16+(v x 17+(v x 18+(v x 19+(v x 20+(v x 21+(v x 22+(v x 23+(v x 24+(v x 25+(v x 26+(v x 27+(v x 28+(v x 29+(v x 30+(v x 31+(v x 32+(v x 33+(v x 34+(v x 35+(v x 36+(v x 37+(v x 38+(v x 39+(v x 40+(v x 41+(v x 42+(v x 43+(v x 44+(v x 45+(v x 46+(v x 47+(v x 48+(v x 49+(v x 50+(v x 51+(0)))))))))))))))))))))))))))))))))))))))))))))))))))) := rfl
theorem boolean_floor (x : Nat → Bool) : 1≤energy x := by
  rw [expand_energy]
  linarith only [h0 x,h1 x,h2 x,h3 x,h4 x,h5 x,h6 x,h7 x,h8 x,h9 x,h10 x,h11 x]
def witness (i : Nat) := (6640980:Nat).testBit (i-1)
theorem optimum : IsLeast (Set.range energy) 1 := by
  exact ⟨⟨witness,by decide +kernel⟩,by rintro _ ⟨x,rfl⟩; exact boolean_floor x⟩
theorem cut_sum (y e : Nat → ℝ)
    (r0 : 2 ≤ (1-y 23)+(1-y 22)+(1-y 21)+(1-y 20)+e 6+e 7+e 8+e 9)
    (r1 : 2 ≤ (1-y 19)+(1-y 18)+(1-y 17)+(1-y 16)+e 10+e 11+e 12+e 13)
    (r2 : 2 ≤ (1-y 15)+(1-y 14)+(1-y 13)+(1-y 12)+e 14+e 15+e 16+e 17)
    (r3 : 2 ≤ (1-y 11)+(1-y 10)+(1-y 9)+(1-y 8)+e 18+e 19+e 20+e 21)
    (r4 : 2 ≤ (1-y 7)+(1-y 6)+(1-y 5)+(1-y 4)+e 22+e 23+e 24+e 25)
    (r5 : 2 ≤ (1-y 3)+(1-y 2)+(1-y 1)+e 0+e 1+e 2+e 26+e 27+e 28)
    (r6 : 2 ≤ (y 1)+(y 4)+(y 19)+(y 22)+e 29+e 30+e 31+e 38)
    (r7 : 2 ≤ (y 2)+(y 5)+(y 8)+(y 23)+e 32+e 33+e 34+e 39)
    (r8 : 2 ≤ (y 3)+(y 6)+(y 9)+(y 12)+e 35+e 36+e 37+e 40)
    (r9 : 2 ≤ (y 7)+(y 10)+(y 13)+(y 16)+e 41+e 42+e 43+e 44)
    (r10 : 2 ≤ (y 11)+(y 14)+(y 17)+(y 20)+e 45+e 46+e 47+e 48)
    (r11 : 2 ≤ (y 15)+(y 18)+(y 21)+e 3+e 4+e 5+e 49+e 50+e 51) :
    1 ≤ e 0+e 1+e 2+e 3+e 4+e 5+e 6+e 7+e 8+e 9+e 10+e 11+e 12+e 13+e 14+e 15+e 16+e 17+e 18+e 19+e 20+e 21+e 22+e 23+e 24+e 25+e 26+e 27+e 28+e 29+e 30+e 31+e 32+e 33+e 34+e 35+e 36+e 37+e 38+e 39+e 40+e 41+e 42+e 43+e 44+e 45+e 46+e 47+e 48+e 49+e 50+e 51 := by linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11]
end GroupG.ActualHall
