import re, sys
sys.path.insert(0, '/home/claude/build')
from bupd4 import patch_lean
stamp = sys.argv[1]
src = open('/home/claude/001/lean/ProjectC.lean', encoding='utf-8').read()
s = open('/home/claude/lean/projc/M6.lean', encoding='utf-8').read()
s = re.sub(r'^import .*\n', '', s, flags=re.M).replace("set_option linter.style.longLine false\n", "").strip() + "\n"
new = "/-! # ===== Section §81 added by Fable (2026-11-25, UTC, Opus 5) ===== -/\n\n" + s + "\n"
k = src.index("/-! # §10  The ledger")
src = src[:k] + new + src[k:]
have = set(m.group(1) for m in re.finditer(
    r'(?:^|\n)(?:@\[[^\]]*\]\s*\n)?(?:private )?(?:noncomputable )?'
    r'(?:theorem|lemma|def|abbrev|structure|instance) ([^\s({:\[]+)', src))
src, report = patch_lean(src, have)
src = src.rstrip(); assert src.endswith("-/"); src = src[:-2].rstrip()
assert src.endswith("=" * 80); src = src[:-80].rstrip()
src = src + "\n" + open('log10.txt', encoding='utf-8').read().replace("@STAMP@", stamp) + "=" * 80 + "\n-/\n"
open('/home/claude/001/lean/ProjectC.lean', 'w', encoding='utf-8').write(src)
print("assembled", len(src))
for r in report: print("row %d: %s, %d names%s" % (r[0], r[1], r[2], (", DROPPED " + ",".join(r[3])) if r[3] else ""))
