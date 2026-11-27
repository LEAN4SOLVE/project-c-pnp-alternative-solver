import re,sys
stamp=sys.argv[1]
src=open('/home/claude/001/lean/ProjectC.lean',encoding='utf-8').read()
def body(p):
    s=open('/home/claude/lean/projc/'+p,encoding='utf-8').read()
    s=re.sub(r'^import .*\n','',s,flags=re.M)
    s=s.replace("set_option linter.style.longLine false\n","")
    s=s.replace("open Real MeasureTheory\n","open MeasureTheory\n",1).replace("open Real\n","",1)
    return s.strip()+"\n"
new="/-! # ===== Sections §45–§47 added by Fable (2026-11-25, UTC, Opus 5) ===== -/\n\n"+body('K1.lean')+"\n"+body('K2.lean')+"\n"
k=src.index("/-! # §10  The ledger")
src=src[:k]+new+src[k:]
def addto(src, i, names, extra):
    key="  ⟨%d, "%i
    a=src.index(key); b=src.index("⟩",a)
    while src[b-1]=='\\': b=src.index("⟩",b+1)
    seg=src[a:b]
    # append names into the bracket list and extra text into the note
    lb=seg.index('['); rb=seg.index(']',lb)
    seg=seg[:rb]+(", " if seg[lb+1:rb].strip() else "")+", ".join("``"+n for n in names)+seg[rb:]
    assert seg.rstrip().endswith('"')
    seg=seg.rstrip()[:-1]+" "+extra+'"'
    return src[:a]+seg+src[b:]
src=addto(src,7,["circuitSat_iff_cnfSat","circuitCnf_size"],
  "UPDATE (Fable): the combinatorial half of Cook-Levin is now PROVED - Circuit-SAT reduces to 3-SAT exactly, in linear size, with every clause of width at most 3 (circuitSat_iff_cnfSat). OPEN: the machine half (a TM2 running in T(N) steps is simulated by a circuit of size O(T(N)^2)) and optimality of the basis.")
src=addto(src,32,["decodable_basin_has_positive_volume","volume_solutionBasin"],
  "UPDATE (Fable): the first measure statement over starts is proved - the decodable set has volume at least M^(-N), against the conjectured measure >= 1/2.")
src=addto(src,59,["swar_majority_lane"],"(Fable: also in counting form.)")
src=addto(src,71,["swar_majority_lane"],"(Fable: also in counting form.)")
rows=open('rows7.txt',encoding='utf-8').read()
a=src.index("  ⟨536, receipt,"); b=src.index("\n]\n",a)
src=src[:b]+rows.rstrip("\n")+src[b:]
old="§36–§43 (Fable), appended in sequence; then §10 ledger,"
if old in src: src=src.replace(old,"§36–§43 (Fable), §44 (Sonnet), §45–§47 (Fable), appended in sequence; then §10 ledger,")
src=src.rstrip(); assert src.endswith("-/"); src=src[:-2].rstrip(); assert src.endswith("="*80)
src=src[:-80].rstrip()+"\n"+open('log5.txt',encoding='utf-8').read().replace("@STAMP@",stamp)+"="*80+"\n-/\n"
open(sys.argv[2],'w',encoding='utf-8').write(src); print("assembled",len(src))
