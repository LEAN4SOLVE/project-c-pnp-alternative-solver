import re
NOTE = {
 6: "Fable 2026-11-25 (§81): and a warning for this row - the soft-max potential CANNOT certify this threshold. At the centroid, for every system with at least 8 clauses, Phi <= 1/4 < 1 while the total energy is M/8 >= 1 (softmax_sublevel_does_not_bound_energy), so {Phi < 1} is not inside {E < 1}.",
 7: "Fable 2026-11-25 (§81): REFINEMENT - Phi is a smoothed MAXIMUM, not the sum. A bound on Phi bounds only the worst clause (softmax_bounds_max_not_sum), and at the centroid Phi <= 1/4 while E = M/8, so descending Phi cannot certify the decoder's threshold, however fast the descent is.",
 21: "Fable 2026-11-25 (§81): the centroid is already inside {Phi < 1} for every system with at least 8 clauses while its total energy is M/8, so a soft-max descent from the centroid certifies nothing about the decoder's threshold.",
 30: "Fable 2026-11-25 (§81): the amortized drop must be measured in the TOTAL energy, not in the soft-max potential - the centroid lies in {Phi < 1} while E = M/8 >= 1 (softmax_sublevel_strictly_larger), so a potential-descent route cannot close this row by itself.",
 81: "Fable 2026-11-25 (§81): a second refinement, in the other direction - Phi is an exact Lyapunov function and the sweep lowers it monotonically, but its sublevel set at 1 CONTAINS the centroid (Phi <= 1/4 there while E = M/8), so Lyapunov descent on Phi is not descent towards the decoder's threshold. The ordered-sweep census in rust/sandbox_fable4.rs shows exactly this: Phi falls monotonically on every run and the total energy never reaches 1.",
}
ADDN = {
 6: ["softmax_sublevel_does_not_bound_energy"],
 7: ["softmax_bounds_max_not_sum","softmax_origin_sandwich","clauseEnergy_origin_eq_eighth"],
 21: ["softmax_sublevel_does_not_bound_energy"],
 30: ["softmax_sublevel_strictly_larger"],
 81: ["softmax_sublevel_strictly_larger","softmax_origin_sandwich","one_lt_M_pow_eight"],
}
ENT = re.compile(r'⟨(\d+),\s*(\w+),\s*\[(.*?)\],\s*"((?:[^"\\]|\\.)*)"⟩', re.S)
def patch_lean(src, have):
    cur = {int(a): (b, c, d) for a, b, c, d in ENT.findall(src)}
    out = []
    for n in sorted(NOTE):
        rid = 1000 + n
        st, names_s, note = cur[rid]
        names = [x.strip().lstrip('`') for x in names_s.split(',') if x.strip()]
        dropped = []
        for x in ADDN.get(n, []):
            if x in names: continue
            if x not in have: dropped.append(x); continue
            names.append(x)
        mnote = (note.rstrip() + " " + NOTE[n]).strip()
        ns = ", ".join("``" + x for x in names)
        a = src.index("  ⟨%d, " % rid); b = src.index("⟩", a)
        while src[b-1] == '\\': b = src.index("⟩", b+1)
        src = src[:a] + '  ⟨%d, %s, [%s],\n    "%s"' % (rid, st, ns, mnote) + src[b:]
        out.append((rid, st, len(names), dropped))
    return src, out
