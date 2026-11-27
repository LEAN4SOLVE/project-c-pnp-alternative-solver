#!/usr/bin/env python3
"""Index every distinct .lean blob in the git history (all refs) -> ledger/LEAN_HISTORY_INDEX.md.  Sonnet 2026-11-27.
Usage: python3 -I tools/lean_history_index.py <repo-root> <UTC-stamp>"""
import subprocess, sys, re, collections
R, STAMP = sys.argv[1], sys.argv[2]
def sh(*a): return subprocess.run(a, cwd=R, capture_output=True, text=True, errors='replace').stdout
revs = sh('git','rev-list','--all','--reverse').split()   # oldest first
first = collections.OrderedDict()
for rev in revs:
    for line in sh('git','ls-tree','-r',rev).split('\n'):
        if not line: continue
        meta, path = line.split('\t')
        if path.endswith('.lean'):
            blob = meta.split()[2]
            first.setdefault(blob, (rev, path))
DECL = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)*(theorem|lemma)\s', re.M)
rows = []
for blob, (rev, path) in first.items():
    txt = sh('git','cat-file','-p',blob)
    info = sh('git','show','-s','--format=%an|%cI',rev).strip()
    rows.append((info.split('|')[1], path, blob, rev, info.split('|')[0], len(txt.encode()), len(DECL.findall(txt))))
rows.sort()
out = [f"# Lean history index — {STAMP} (Sonnet)\n",
 "Every distinct `.lean` blob reachable in the git history of this repository, oldest first, with a GitLab permalink to the exact file.",
 "Regenerate with `python3 -I tools/lean_history_index.py . <UTC>`.  Commit hashes are identical to the former GitHub history.\n",
 f"{len(rows)} distinct blobs.\n",
 "| first commit date | path | blob | commit | author | bytes | theorem/lemma decls |","|---|---|---|---|---|---:|---:|"]
for d,p,b,r,a,n,k in rows:
    out.append(f"| {d[:19]}Z | `{p}` | `{b[:10]}` | [{r[:8]}](https://gitlab.com/bbarry88/001/-/blob/{r}/{p}) | {a} | {n} | {k} |")
open(R+'/ledger/LEAN_HISTORY_INDEX.md','w',encoding='utf-8').write('\n'.join(out)+'\n')
print(len(rows),'blobs')
