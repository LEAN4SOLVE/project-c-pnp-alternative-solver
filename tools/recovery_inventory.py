#!/usr/bin/env python3
"""Recovery inventory (Sonnet 2026-11-26): diff declaration names of every historical .lean blob + container scratch files against lean/ProjectC.lean. Output: /tmp/rec/missing.json. Run from anywhere after creating /tmp/rec."""
import re,subprocess,sys,json,os,glob,collections
R='/home/claude/001'
def sh(*a,inp=None):
    return subprocess.run(a,cwd=R,capture_output=True,text=True,errors='replace').stdout
DECL=re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|partial\s+|unsafe\s+)*(theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|axiom)\s+([^\s:({\[⦃]+)',re.M)
def names(text):
    out=set()
    ns=[]
    # track namespaces crudely
    for line in text.split('\n'):
        m=re.match(r'^namespace\s+(\S+)',line)
        if m: ns.append(m.group(1))
        m=re.match(r'^end\s+(\S+)',line)
        if m and ns and ns[-1]==m.group(1): ns.pop()
        m=DECL.match(line)
        if m:
            n=m.group(2)
            out.add(n); 
            out.add('.'.join(ns+[n]) if ns else n)
    return out
canon=open(R+'/lean/ProjectC.lean',encoding='utf-8').read()
cn=names(canon)
cnshort={n.split('.')[-1] for n in cn}
sources=collections.OrderedDict()
# all blobs of any .lean file in history
revs=sh('git','rev-list','--all').split()
seen={}
for rev in revs:
    for line in sh('git','ls-tree','-r',rev).split('\n'):
        if '.lean' in line:
            meta,path=line.split('\t'); blob=meta.split()[2]
            if path.endswith('.lean') and blob not in seen: seen[blob]=(rev[:8],path)
print('distinct lean blobs in history:',len(seen))
allmiss=collections.defaultdict(list)
for blob,(rev,path) in seen.items():
    t=sh('git','cat-file','-p',blob)
    for n in names(t):
        if n not in cn and n.split('.')[-1] not in cnshort:
            allmiss[n].append(f'{path}@{rev}')
# container scratch
for p in glob.glob('/opt/lean/work/**/*.lean',recursive=True)+glob.glob('/opt/lean/mathenv/*.lean')+glob.glob('/home/claude/**/*.lean',recursive=True):
    if '/001/' in p: continue
    t=open(p,encoding='utf-8',errors='replace').read()
    for n in names(t):
        if n not in cn and n.split('.')[-1] not in cnshort:
            allmiss[n].append('FS:'+p)
json.dump(allmiss,open('/tmp/rec/missing.json','w'),indent=0)
print('missing names:',len(allmiss))
srcc=collections.Counter(s.split('@')[0] if not s.startswith('FS') else s for v in allmiss.values() for s in v)
for s,c in srcc.most_common(40): print(c,s)
