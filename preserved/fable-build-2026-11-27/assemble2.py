import re,sys
stamp=sys.argv[1]
src=open('/home/claude/001/lean/ProjectC.lean',encoding='utf-8').read()
def body(p):
    s=open('/home/claude/lean/projc/'+p,encoding='utf-8').read()
    s=re.sub(r'^import .*\n','',s,flags=re.M)
    return s.replace("set_option linter.style.longLine false\n","").replace("open Real\n","",1).strip()+"\n"
new="/-! # ===== Sections §29–§32 added by Fable (2026-11-25, UTC) on top of Sonnet's §28 ===== -/\n\n"+body('G1.lean')+"\n"+body('G2.lean')+"\n"
k=src.index("/-! # §10  The ledger")
src=src[:k]+new+src[k:]
rows=open('rows5.txt',encoding='utf-8').read()
a=src.index("  ⟨413, receipt, [],"); b=src.index("\n]\n",a)
src=src[:b]+rows.rstrip("\n")+src[b:]
old="Section order: §0–§9 (Sonnet), §12–§27 (Fable, appended in sequence), then §10 ledger,"
assert old in src
src=src.replace(old,"Section order: §0–§9 (Sonnet), §12–§27 (Fable), §28 (Sonnet), §29–§32 (Fable), appended in sequence; then §10 ledger,")
src=src.rstrip(); assert src.endswith("-/"); src=src[:-2].rstrip(); assert src.endswith("="*80)
src=src[:-80].rstrip()+"\n"+open('log3.txt',encoding='utf-8').read().replace("@STAMP@",stamp)+"="*80+"\n-/\n"
old2="  let openNames : List Name := [``open_matter_032_flow_polynomial_convergence]\n"
assert old2 in src
src=src.replace(old2,"")
old3="if ax == ``sorryAx && openNames.contains name then nOpen := nOpen + 1"
assert old3 in src
src=src.replace(old3,"if ax == ``sorryAx && (name.toString).startsWith \"open_matter_\" then nOpen := nOpen + 1")
open(sys.argv[2],'w',encoding='utf-8').write(src); print(len(src))
