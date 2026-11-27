import re, sys
sys.path.insert(0, '/home/claude/build')
import bupd, bupd2
U = dict(bupd.U); U.update(bupd2.U)
SMAP = bupd.SMAP
RANK = {"provedRefined": 4, "refuted": 3, "proved": 3, "partlyProved": 2,
        "definitionEncoded": 1, "receipt": 1, "openMatter": 0}
stamp = sys.argv[1]
src = open('/home/claude/001/lean/ProjectC.lean', encoding='utf-8').read()

def body(path):
    s = open('/home/claude/lean/projc/' + path, encoding='utf-8').read()
    s = re.sub(r'^import .*\n', '', s, flags=re.M)
    s = s.replace("set_option linter.style.longLine false\n", "")
    s = s.replace("open Real MeasureTheory\n", "open MeasureTheory\n", 1).replace("open Real\n", "", 1)
    return s.strip() + "\n"

new = ("/-! # ===== Sections §65, §66 and §75 added by Fable (2026-11-25, UTC, Opus 5), merged onto\n"
       "GPT Astra's 50a8227 (§67–§74). ===== -/\n\n"
       + body('M1.lean') + "\n" + body('M2.lean') + "\n"
       + body('M3.lean').replace("open MeasureTheory\n", "", 1) + "\n")
k = src.index("/-! # §10  The ledger")
src = src[:k] + new + src[k:]

decl = re.compile(r'(?:^|\n)(?:@\[[^\]]*\]\s*)?(?:private\s+)?(?:noncomputable\s+)?'
                  r'(?:theorem|lemma|def|abbrev|structure|instance)\s+', re.M)
have = set()
for m in re.finditer(r'(?:^|\n)(?:@\[[^\]]*\]\s*\n)?(?:private )?(?:noncomputable )?'
                     r'(?:theorem|lemma|def|abbrev|structure|instance) ([^\s({:\[]+)', src):
    have.add(m.group(1))

ent = re.compile(r'⟨(\d+),\s*(\w+),\s*\[(.*?)\],\s*"((?:[^"\\]|\\.)*)"⟩', re.S)
cur = {int(a): (b, c, d) for a, b, c, d in ent.findall(src)}
report = []
for n, (st, names, note) in sorted(U.items()):
    rid = 1000 + n
    tst, tnames, tnote = cur[rid]
    mst = SMAP[st]
    best = mst if RANK[mst] > RANK[tst] else (tst if RANK[tst] > RANK[mst] else
           ("provedRefined" if "provedRefined" in (mst, tst) else mst))
    tl = [x.strip().lstrip('`') for x in tnames.split(',') if x.strip()]
    merged, dropped = list(tl), []
    for x in names:
        if x in merged: continue
        if x not in have: dropped.append(x); continue
        merged.append(x)
    tail = note
    i = note.find("Fable 2026-11-25")
    if i >= 0: tail = note[i:]
    mnote = tnote.rstrip()
    if "Fable 2026-11-25" not in mnote:
        mnote = (mnote + " " + tail).strip()
    ns = ", ".join("``" + x for x in merged)
    a = src.index("  ⟨%d, " % rid); b = src.index("⟩", a)
    while src[b-1] == '\\': b = src.index("⟩", b+1)
    src = src[:a] + '  ⟨%d, %s, [%s],\n    "%s"' % (rid, best, ns, mnote) + src[b:]
    report.append((rid, tst, mst, best, len(merged), dropped))

src = src.rstrip(); assert src.endswith("-/"); src = src[:-2].rstrip()
assert src.endswith("=" * 80); src = src[:-80].rstrip()
src = src + "\n" + open('log8.txt', encoding='utf-8').read().replace("@STAMP@", stamp) + "=" * 80 + "\n-/\n"
open('/home/claude/001/lean/ProjectC.lean', 'w', encoding='utf-8').write(src)
print("merged lean:", len(src))
for r in report:
    print("row %d: %s + %s -> %s, %d names%s" % (r[0], r[1], r[2], r[3], r[4],
          (", DROPPED " + ",".join(r[5])) if r[5] else ""))
