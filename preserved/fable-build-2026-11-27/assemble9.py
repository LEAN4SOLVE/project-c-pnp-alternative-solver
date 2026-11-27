import re, sys
sys.path.insert(0, '/home/claude/build')
from bupd5 import patch_lean
stamp = sys.argv[1]
src = open('/home/claude/001/lean/ProjectC.lean', encoding='utf-8').read()
new_body = open('/home/claude/lean/projc/New.lean', encoding='utf-8').read()
new_body = re.sub(r'^import .*\n', '', new_body, flags=re.M)
new_body = new_body.replace("set_option linter.style.longLine false\n", "")
new_body = new_body.strip() + "\n"
new = ("/-! # ===== Sections §84, §85, §86 and §87 added by Fable (2026-11-25, UTC, Opus 5) ===== -/\n\n"
       + new_body + "\n")
k = src.index("/-! # §10  The ledger")
src = src[:k] + new + src[k:]
have = set(m.group(1) for m in re.finditer(
    r'(?:^|\n)(?:@\[[^\]]*\]\s*\n)?(?:open Classical in\n)?(?:private )?(?:noncomputable )?'
    r'(?:theorem|lemma|def|abbrev|structure|instance) ([^\s({:\[]+)', src))
src, report = patch_lean(src, have)
src = src.rstrip(); assert src.endswith("-/"); src = src[:-2].rstrip()
assert src.endswith("=" * 80); src = src[:-80].rstrip()
src = src + "\n" + open('log11.txt', encoding='utf-8').read().replace("@STAMP@", stamp) + "=" * 80 + "\n-/\n"
open('/home/claude/001/lean/ProjectC.lean', 'w', encoding='utf-8').write(src)
print("assembled", len(src))
for r in report: print("row %d: %s -> %s, %d names%s" % (r[0], r[1], r[2], r[3], (", DROPPED " + ",".join(r[4])) if r[4] else ""))
