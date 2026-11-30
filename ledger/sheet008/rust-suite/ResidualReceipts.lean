import ProjectC
open ResidualDiagram
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
namespace MixedSeed
def graph (i : Nat) : Node := ([.leaf false,.leaf true,.test 0 1 0,.test 2 0 2] : List Node)[i]?.getD (.leaf false)
def layer0 : List Row := [⟨⟨{{(0,false)},{(0,false),(2,true)},{(0,true),(1,true),(2,true)},{(1,false),(1,true),(2,true)},{(2,true)}},{({0,2},1)}⟩,3,0,1⟩]
def layer1 : List Row := [⟨⟨{∅,{(0,false)},{(0,true),(1,true)},{(1,false),(1,true)}},{({0},1)}⟩,0,0,0⟩,
  ⟨⟨{{(0,false)}},{({0},0)}⟩,2,0,1⟩]
def layer2 : List Row := [⟨⟨∅,{(∅,0)}⟩,1,0,0⟩,
  ⟨⟨{∅},{(∅,1)}⟩,0,0,0⟩]
def layer3 : List Row := []
def steps : List (Nat × List Row) := [(2,layer1),(0,layer2),(1,layer3)]
theorem replay : check graph layer0 steps=true := by decide +kernel
def rootRow : Row := ⟨⟨{{(0,false)},{(0,false),(2,true)},{(0,true),(1,true),(2,true)},{(1,false),(1,true),(2,true)},{(2,true)}},{({0,2},1)}⟩,3,0,1⟩
theorem all_inputs (a : Nat → Bool) : Holds rootRow.f a ↔ value graph a rootRow.id=true :=
  replay_exact graph layer0 steps replay rootRow (by exact List.mem_cons_self) a
theorem numeric_count : ((List.range 8).filter (fun x => value graph (fun i => x.testBit i) rootRow.id)).length = 2 := by decide +kernel
theorem corrupted_rejected : check graph [{rootRow with low := 2}] steps=false := by decide +kernel
#print axioms all_inputs
end MixedSeed

namespace GuardedEquality
def graph (i : Nat) : Node := ([.leaf false,.leaf true,.test 1 1 0,.test 1 0 1,.test 0 2 3] : List Node)[i]?.getD (.leaf false)
def layer0 : List Row := [⟨⟨{{(0,false),(1,true),(2,false)},{(0,false),(1,true),(2,true)},{(0,true),(1,false),(3,false)},{(0,true),(1,false),(3,true)}},∅⟩,4,0,1⟩]
def layer1 : List Row := [⟨⟨{{(1,false),(3,false)},{(1,false),(3,true)}},∅⟩,2,0,1⟩,
  ⟨⟨{{(1,true),(2,false)},{(1,true),(2,true)}},∅⟩,3,2,0⟩]
def layer2 : List Row := [⟨⟨∅,∅⟩,1,0,0⟩,
  ⟨⟨{{(3,false)},{(3,true)}},∅⟩,0,0,0⟩,
  ⟨⟨{{(2,false)},{(2,true)}},∅⟩,0,1,1⟩]
def layer3 : List Row := [⟨⟨{{(3,false)},{(3,true)}},∅⟩,0,0,0⟩,
  ⟨⟨{∅},∅⟩,0,0,0⟩]
def layer4 : List Row := [⟨⟨{∅},∅⟩,0,0,0⟩]
def steps : List (Nat × List Row) := [(0,layer1),(1,layer2),(2,layer3),(3,layer4)]
theorem replay : check graph layer0 steps=true := by decide +kernel
def rootRow : Row := ⟨⟨{{(0,false),(1,true),(2,false)},{(0,false),(1,true),(2,true)},{(0,true),(1,false),(3,false)},{(0,true),(1,false),(3,true)}},∅⟩,4,0,1⟩
theorem all_inputs (a : Nat → Bool) : Holds rootRow.f a ↔ value graph a rootRow.id=true :=
  replay_exact graph layer0 steps replay rootRow (by exact List.mem_cons_self) a
theorem numeric_count : ((List.range 16).filter (fun x => value graph (fun i => x.testBit i) rootRow.id)).length = 8 := by decide +kernel
theorem corrupted_rejected : check graph [{rootRow with low := 2}] steps=false := by decide +kernel
#print axioms all_inputs
end GuardedEquality

namespace NaeFive
def graph (i : Nat) : Node := ([.leaf false,.leaf true] : List Node)[i]?.getD (.leaf false)
def layer0 : List Row := [⟨⟨{{(0,false),(1,false),(2,false)},{(0,false),(1,false),(3,false)},{(0,false),(1,false),(4,false)},{(0,false),(2,false),(3,false)},{(0,false),(2,false),(4,false)},{(0,false),(3,false),(4,false)},{(0,true),(1,true),(2,true)},{(0,true),(1,true),(3,true)},{(0,true),(1,true),(4,true)},{(0,true),(2,true),(3,true)},{(0,true),(2,true),(4,true)},{(0,true),(3,true),(4,true)},{(1,false),(2,false),(3,false)},{(1,false),(2,false),(4,false)},{(1,false),(3,false),(4,false)},{(1,true),(2,true),(3,true)},{(1,true),(2,true),(4,true)},{(1,true),(3,true),(4,true)},{(2,false),(3,false),(4,false)},{(2,true),(3,true),(4,true)}},∅⟩,0,0,1⟩]
def layer1 : List Row := [⟨⟨{{(1,false),(2,false),(3,false)},{(1,false),(2,false),(4,false)},{(1,false),(3,false),(4,false)},{(1,true),(2,true)},{(1,true),(2,true),(3,true)},{(1,true),(2,true),(4,true)},{(1,true),(3,true)},{(1,true),(3,true),(4,true)},{(1,true),(4,true)},{(2,false),(3,false),(4,false)},{(2,true),(3,true)},{(2,true),(3,true),(4,true)},{(2,true),(4,true)},{(3,true),(4,true)}},∅⟩,0,0,1⟩,
  ⟨⟨{{(1,false),(2,false)},{(1,false),(2,false),(3,false)},{(1,false),(2,false),(4,false)},{(1,false),(3,false)},{(1,false),(3,false),(4,false)},{(1,false),(4,false)},{(1,true),(2,true),(3,true)},{(1,true),(2,true),(4,true)},{(1,true),(3,true),(4,true)},{(2,false),(3,false)},{(2,false),(3,false),(4,false)},{(2,false),(4,false)},{(2,true),(3,true),(4,true)},{(3,false),(4,false)}},∅⟩,0,1,2⟩]
def layer2 : List Row := [⟨⟨{{(2,false),(3,false),(4,false)},{(2,true)},{(2,true),(3,true)},{(2,true),(3,true),(4,true)},{(2,true),(4,true)},{(3,true)},{(3,true),(4,true)},{(4,true)}},∅⟩,0,0,1⟩,
  ⟨⟨{{(2,false),(3,false)},{(2,false),(3,false),(4,false)},{(2,false),(4,false)},{(2,true),(3,true)},{(2,true),(3,true),(4,true)},{(2,true),(4,true)},{(3,false),(4,false)},{(3,true),(4,true)}},∅⟩,0,1,2⟩,
  ⟨⟨{{(2,false)},{(2,false),(3,false)},{(2,false),(3,false),(4,false)},{(2,false),(4,false)},{(2,true),(3,true),(4,true)},{(3,false)},{(3,false),(4,false)},{(4,false)}},∅⟩,0,2,3⟩]
def layer3 : List Row := [⟨⟨{∅,{(3,true)},{(3,true),(4,true)},{(4,true)}},∅⟩,0,0,0⟩,
  ⟨⟨{{(3,false),(4,false)},{(3,true)},{(3,true),(4,true)},{(4,true)}},∅⟩,0,0,1⟩,
  ⟨⟨{{(3,false)},{(3,false),(4,false)},{(3,true),(4,true)},{(4,false)}},∅⟩,0,1,2⟩,
  ⟨⟨{∅,{(3,false)},{(3,false),(4,false)},{(4,false)}},∅⟩,0,0,0⟩]
def layer4 : List Row := [⟨⟨{∅,{(4,true)}},∅⟩,0,0,0⟩,
  ⟨⟨{{(4,false)},{(4,true)}},∅⟩,0,0,0⟩,
  ⟨⟨{∅,{(4,false)}},∅⟩,0,0,0⟩]
def layer5 : List Row := [⟨⟨{∅},∅⟩,0,0,0⟩]
def steps : List (Nat × List Row) := [(0,layer1),(1,layer2),(2,layer3),(3,layer4),(4,layer5)]
theorem replay : check graph layer0 steps=true := by decide +kernel
def rootRow : Row := ⟨⟨{{(0,false),(1,false),(2,false)},{(0,false),(1,false),(3,false)},{(0,false),(1,false),(4,false)},{(0,false),(2,false),(3,false)},{(0,false),(2,false),(4,false)},{(0,false),(3,false),(4,false)},{(0,true),(1,true),(2,true)},{(0,true),(1,true),(3,true)},{(0,true),(1,true),(4,true)},{(0,true),(2,true),(3,true)},{(0,true),(2,true),(4,true)},{(0,true),(3,true),(4,true)},{(1,false),(2,false),(3,false)},{(1,false),(2,false),(4,false)},{(1,false),(3,false),(4,false)},{(1,true),(2,true),(3,true)},{(1,true),(2,true),(4,true)},{(1,true),(3,true),(4,true)},{(2,false),(3,false),(4,false)},{(2,true),(3,true),(4,true)}},∅⟩,0,0,1⟩
theorem all_inputs (a : Nat → Bool) : Holds rootRow.f a ↔ value graph a rootRow.id=true :=
  replay_exact graph layer0 steps replay rootRow (by exact List.mem_cons_self) a
theorem numeric_count : ((List.range 32).filter (fun x => value graph (fun i => x.testBit i) rootRow.id)).length = 0 := by decide +kernel
theorem unsat (a : Nat → Bool) : ¬ Holds rootRow.f a := by rw [all_inputs, value]; change ¬ false=true; decide
theorem corrupted_rejected : check graph [{rootRow with low := 2}] steps=false := by decide +kernel
#print axioms all_inputs
end NaeFive

namespace ParityAndClause
def graph (i : Nat) : Node := ([.leaf false,.leaf true,.test 0 0 1,.test 3 0 1,.test 3 2 0,.test 1 3 4] : List Node)[i]?.getD (.leaf false)
def layer0 : List Row := [⟨⟨{{(0,true),(1,false)}},{({1,3},1)}⟩,5,0,1⟩]
def layer1 : List Row := [⟨⟨∅,{({3},1)}⟩,3,0,1⟩,
  ⟨⟨{{(0,true)}},{({3},0)}⟩,4,2,3⟩]
def layer2 : List Row := [⟨⟨∅,{(∅,1)}⟩,0,0,0⟩,
  ⟨⟨∅,{(∅,0)}⟩,1,0,0⟩,
  ⟨⟨{{(0,true)}},{(∅,0)}⟩,2,0,1⟩,
  ⟨⟨{{(0,true)}},{(∅,1)}⟩,0,0,0⟩]
def layer3 : List Row := [⟨⟨{∅},{(∅,0)}⟩,0,0,0⟩,
  ⟨⟨∅,{(∅,0)}⟩,1,0,0⟩]
def layer4 : List Row := []
def steps : List (Nat × List Row) := [(1,layer1),(3,layer2),(0,layer3),(2,layer4)]
theorem replay : check graph layer0 steps=true := by decide +kernel
def rootRow : Row := ⟨⟨{{(0,true),(1,false)}},{({1,3},1)}⟩,5,0,1⟩
theorem all_inputs (a : Nat → Bool) : Holds rootRow.f a ↔ value graph a rootRow.id=true :=
  replay_exact graph layer0 steps replay rootRow (by exact List.mem_cons_self) a
theorem numeric_count : ((List.range 16).filter (fun x => value graph (fun i => x.testBit i) rootRow.id)).length = 6 := by decide +kernel
theorem corrupted_rejected : check graph [{rootRow with low := 2}] steps=false := by decide +kernel
#print axioms all_inputs
end ParityAndClause
