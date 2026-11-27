import re, sys
sys.path.insert(0, '/home/claude/build')
from bupd6 import patch_lean
stamp = sys.argv[1]
src = open('/home/claude/001/lean/ProjectC.lean', encoding='utf-8').read()
new_body = open('/home/claude/lean/projc/New.lean', encoding='utf-8').read()
new_body = re.sub(r'^import .*\n', '', new_body, flags=re.M)
new_body = new_body.replace("set_option linter.style.longLine false\n", "")
new = ("/-! # ===== Sections §86, §87, §88 and §89 added by Fable (2026-11-25, UTC, Opus 5), merged onto\n"
       "GPT Astra's cf83f00 (§84-§85). ===== -/\n\n" + new_body.strip() + "\n\n")
k = src.index("/-! # §10  The ledger")
src = src[:k] + new + src[k:]
have = set(m.group(1) for m in re.finditer(
    r'(?:^|\n)(?:@\[[^\]]*\]\s*\n)?(?:open Classical in\n)?(?:private )?(?:noncomputable )?'
    r'(?:theorem|lemma|def|abbrev|structure|instance) ([^\s({:\[]+)', src))
src, report = patch_lean(src, have)
marker = "=" * 80 + "\n-/"
i = src.rindex(marker)
log = open('log12.txt', encoding='utf-8').read().replace("@STAMP@", stamp)
src = src[:i] + log + marker + src[i + len(marker):]
open('/home/claude/001/lean/ProjectC.lean', 'w', encoding='utf-8').write(src)
print("assembled", len(src))
for r in report: print("row %d: %s -> %s, %d names%s" % (r[0], r[1], r[2], r[3], (", DROPPED " + ",".join(r[4])) if r[4] else ""))
