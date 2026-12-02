"""Reproduce the concrete forced-false gadget and emit ordinary Lean proofs.
Usage: python certificate.py /path/to/cadical (or omit to use the saved LRAT).
"""
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
words, clauses = [], {}
state = 42
for cell in range(256):
    state ^= (state << 13) & (2**64-1)
    state ^= state >> 7
    state ^= (state << 17) & (2**64-1)
    w = state & 7
    words.append(w)
    row, col = divmod(cell,16)
    scope = [row + 1,17 + col,33 + (row + col) % 16]
    clauses[cell+1] = [(-1 if w>>j&1 else 1)*i for j,i in enumerate(scope)]
if len(sys.argv)>1:
    with tempfile.TemporaryDirectory() as tmp:
        f = Path(tmp)/'pin.cnf'
        f.write_text('p cnf 48 196\n' + ''.join(' '.join(map(str,clauses[i]))+' 0\n' for i in range(1,197)))
        ret = subprocess.run([sys.argv[1],'-q','--lrat','--no-binary',str(f),str(root/'latin.lrat')])
        if ret.returncode!=20: raise ValueError('Expected an UNSAT certificate')

s = """import Mathlib.Tactic
namespace D13.Pin
/-- Row-major forbidden bit patterns from xorshift64(42). -/
def words : List Nat := [
"""
s += ',\n'.join('  '+','.join(map(str,words[i:i+16])) for i in range(0,256,16))+']\n'
s += """
def validAt (x : Nat → Bool) (i : Nat) : Prop :=
  x (i/16) = (words[i]!).testBit 0 →
  x (16+i%16) = (words[i]!).testBit 1 →
  x (32+(i/16+i%16)%16) = (words[i]!).testBit 2 → False

private theorem force {b v : Bool} (h : b=v → False) : b = !v := by
  cases b <;> cases v <;> simp_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem prefix_unsat (x : Nat → Bool) (h : ∀ i, i<196 → validAt x i) : False := by
"""
def val(lit): return 'false' if lit>0 else 'true'
def term(i,known):
    ref = f'h {i-1} (by decide)' if i<=196 else f'c{i}'
    return ref + ''.join(f' {known[l]}' for l in clauses[i])

for line in (root/'latin.lrat').read_text().splitlines():
    fields=line.split()
    if fields[1]=='d': continue
    nums=list(map(int,fields))
    key,clause=nums[0],nums[1:nums.index(0)]
    clauses[key]=clause
    known={l:f'a{abs(l)}' for l in clause}
    premise=''.join(f' (a{abs(l)} : x {abs(l)-1} = {val(l)})' for l in clause)
    s+=f'  have c{key}{premise} : False := by\n'
    for hint in nums[nums.index(0)+1:-1]:
        other=[l for l in clauses[hint] if l not in known]
        if not other:
            s+=f'    exact {term(hint,known)}\n'
            break
        [lit]=other
        assert -lit not in known
        name=f'b{abs(lit)}'
        s+=f'    have {name} : x {abs(lit)-1} = {val(-lit)} := force (v := {val(lit)}) (fun z => {term(hint,known|{lit:"z"})})\n'
        known[-lit]=name
    else: raise ValueError(key)
assert not clauses[key]
s+=f'  exact c{key}\n'
s+="""
theorem no_model (x : Nat → Bool) (h : ∀ i, i<256 → validAt x i) : False :=
  prefix_unsat x fun i hi => h i (by omega)
def pinModel (i : Nat) := (110714979869394 : Nat).testBit i
theorem pin_exists : ∀ i : Fin 195, validAt pinModel i := by unfold validAt; decide +kernel
theorem pins_false (x : Nat → Bool) (h : ∀ i, i<195 → validAt x i) : x 12=false := by
  cases he : x 12 with
  | false => rfl
  | true =>
    exfalso; apply prefix_unsat x; intro i hi
    by_cases earlier : i<195
    · exact h i earlier
    · have eq : i=195 := by omega
      subst i
      change x 12=false → x 19=true → x 47=false → False
      intro no; simp [he] at no
end D13.Pin
"""
(root/'D13Pin.lean').write_text(s)
