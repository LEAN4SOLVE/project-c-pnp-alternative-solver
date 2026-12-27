#!/usr/bin/env python3
"""Export the exact Mechanism-15 row generator in a diffable JSON form.

The schema is intentionally explicit: variable ids, edge order, extension
allocation, row family, and GF(2) monomial masks are all included.  This is a
receipt aid, not a solver and not a hardness claim.
"""
import json, sys
from pathlib import Path

def graph(r):
    shifts = [0, 1, 2, 3] if r == 4 else [0, 1, 2, r - 1]
    left = [[] for _ in range(r)]
    right = [[] for _ in range(r)]
    e = 0
    for u in range(r):
        for sh in shifts:
            v = (u + sh) % r
            left[u].append(e); right[v].append(e); e += 1
    return shifts, left, right

def mask(*vars):
    out = 0
    for v in vars: out |= 1 << v
    return out

def rows_for_ext(side, vertex, edges, slot, base, r):
    a,b,c,d = edges
    w = base + 2*slot
    u = w + 1
    e2 = [mask(a,b), mask(a,c), mask(a,d), mask(b,c), mask(b,d), mask(c,d)]
    return [
        {"family":"e2_zero", "side":side, "vertex":vertex, "edges":edges, "w":w, "u":u, "terms": [0] + e2},
        {"family":"weight14_quartic_rewrite", "side":side, "vertex":vertex, "edges":edges, "w":w, "u":u, "terms": [0,mask(a),mask(b),mask(c),mask(d),mask(w,u)]},
        {"family":"w_eq_ab", "side":side, "vertex":vertex, "edges":edges, "w":w, "u":u, "terms": [mask(w),mask(a,b)]},
        {"family":"w_absorption_a", "side":side, "vertex":vertex, "edges":edges, "w":w, "u":u, "terms": [mask(a,w),mask(w)]},
        {"family":"w_absorption_b", "side":side, "vertex":vertex, "edges":edges, "w":w, "u":u, "terms": [mask(b,w),mask(w)]},
        {"family":"u_eq_cd", "side":side, "vertex":vertex, "edges":edges, "w":w, "u":u, "terms": [mask(u),mask(c,d)]},
        {"family":"u_absorption_c", "side":side, "vertex":vertex, "edges":edges, "w":w, "u":u, "terms": [mask(c,u),mask(u)]},
        {"family":"u_absorption_d", "side":side, "vertex":vertex, "edges":edges, "w":w, "u":u, "terms": [mask(d,u),mask(u)]},
    ]

def export(r):
    shifts,left,right = graph(r)
    base = 4*r
    rows=[]; allocation=[]
    for v,edges in enumerate(left):
        slot=v; allocation.append({"side":"left","vertex":v,"edges":edges,"w":base+2*slot,"u":base+2*slot+1})
        rows += rows_for_ext("left",v,edges,slot,base,r)
    for v,edges in enumerate(right):
        if v < 2:
            a,b,c,d=edges
            e2=[mask(a,b),mask(a,c),mask(a,d),mask(b,c),mask(b,d),mask(c,d)]
            rows += [
                {"family":"weight2_e1_zero","side":"right","vertex":v,"edges":edges,"terms":[mask(a),mask(b),mask(c),mask(d)]},
                {"family":"weight2_e2_one","side":"right","vertex":v,"edges":edges,"terms":[0]+e2},
            ]
        else:
            slot=r+v; allocation.append({"side":"right","vertex":v,"edges":edges,"w":base+2*slot,"u":base+2*slot+1})
            rows += rows_for_ext("right",v,edges,slot,base,r)
    return {
        "schema":"ProjectC.weight14.extension.v1",
        "r":r,
        "shifts":shifts,
        "base_edge_variables":base,
        # This matches the guarded Codex implementation exactly: right-side
        # extension slots are indexed as r+v, leaving two unused slots r,r+1.
        "variable_count":8*r,
        "unused_variable_ids":[4*r+2*s+j for s in (r,r+1) for j in (0,1)],
        "exceptional_right_vertices":[0,1],
        "extension_allocation":allocation,
        "row_count":len(rows),
        "rows":rows,
    }

if __name__ == "__main__":
    r = int(sys.argv[1]) if len(sys.argv)>1 else 4
    out = Path(sys.argv[2]) if len(sys.argv)>2 else Path(f"coordination/weight14_extension_r{r}_generators.json")
    out.write_text(json.dumps(export(r), indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({"r":r,"variable_count":8*r,"row_count":len(export(r)["rows"]),"output":str(out)}, sort_keys=True))
