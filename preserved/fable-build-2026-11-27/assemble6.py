import re,sys
sys.path.insert(0,'/home/claude/build')
from bupd2 import patch_lean
stamp=sys.argv[1]
src=open('/home/claude/001/lean/ProjectC.lean',encoding='utf-8').read()
def body(p):
    s=open('/home/claude/lean/projc/'+p,encoding='utf-8').read()
    s=re.sub(r'^import .*\n','',s,flags=re.M)
    s=s.replace("set_option linter.style.longLine false\n","")
    s=s.replace("open Real MeasureTheory\n","",1).replace("open Real\n","",1)
    return s.strip()+"\n"
new="/-! # ===== Section §67 added by Fable (2026-11-25, UTC, Opus 5) ===== -/\n\n"+body('M3.lean')+"\n"
k=src.index("/-! # §10  The ledger")
src=src[:k]+new+src[k:]
src=patch_lean(src)
src=src.rstrip(); assert src.endswith("-/"); src=src[:-2].rstrip(); assert src.endswith("="*80)
src=src[:-80].rstrip()+"\n"+open('log7.txt',encoding='utf-8').read().replace("@STAMP@",stamp)+"="*80+"\n-/\n"
open(sys.argv[2],'w',encoding='utf-8').write(src); print("assembled",len(src))
