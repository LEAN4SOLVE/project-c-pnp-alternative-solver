#!/usr/bin/env python3
"""Independent structural validator for the canonical Mechanism-15 JSON.

It checks allocation, counts, edge incidence and every row's expected GF(2)
monomial mask set.  It does not assert that the extension system is complete
or that any PC degree prediction is true.
"""
import json, sys

def mask(*xs):
    out=0
    for x in xs: out |= 1 << x
    return out

def graph(r):
    shifts=[0,1,2,3] if r==4 else [0,1,2,r-1]
    left=[[] for _ in range(r)]; right=[[] for _ in range(r)]
    e=0
    for u in range(r):
        for sh in shifts:
            v=(u+sh)%r; left[u].append(e); right[v].append(e); e+=1
    return shifts,left,right

def ext_rows(side,v,edges,w,u):
    a,b,c,d=edges; e2=[mask(a,b),mask(a,c),mask(a,d),mask(b,c),mask(b,d),mask(c,d)]
    return [
    ("e2_zero",[0]+e2),("weight14_quartic_rewrite",[0,mask(a),mask(b),mask(c),mask(d),mask(w,u)]),
      ("w_eq_ab",[mask(w),mask(a,b)]),("w_absorption_a",[mask(a,w),mask(w)]),
      ("w_absorption_b",[mask(b,w),mask(w)]),("u_eq_cd",[mask(u),mask(c,d)]),
      ("u_absorption_c",[mask(c,u),mask(u)]),("u_absorption_d",[mask(d,u),mask(u)]),
    ]

def validate(path):
    d=json.load(open(path,encoding='utf-8')); r=d['r']; shifts,left,right=graph(r)
    assert d['schema']=='ProjectC.weight14.extension.v1'
    assert d['shifts']==shifts
    assert d['base_edge_variables']==4*r
    assert d['variable_count']==8*r
    assert d['unused_variable_ids']==[4*r+2*s+j for s in (r,r+1) for j in (0,1)]
    alloc={(x['side'],x['vertex']):(x['edges'],x['w'],x['u']) for x in d['extension_allocation']}
    assert len(alloc)==2*r-2
    expected=[]
    for v,edges in enumerate(left):
        side='left'; w=4*r+2*v; u=w+1; assert alloc[(side,v)]==(edges,w,u)
        expected += [(f,edges,w,u,side,v) for f,terms in ext_rows(side,v,edges,w,u)]
    for v,edges in enumerate(right):
        if v<2:
            a,b,c,e=edges; e2=[mask(a,b),mask(a,c),mask(a,e),mask(b,c),mask(b,e),mask(c,e)]
            expected += [('weight2_e1_zero',edges,None,None,'right',v),('weight2_e2_one',edges,None,None,'right',v)]
        else:
            slot=r+v; w=4*r+2*slot; u=w+1; assert alloc[('right',v)]==(edges,w,u)
            expected += [(f,edges,w,u,'right',v) for f,terms in ext_rows('right',v,edges,w,u)]
    assert len(expected)==16*r-12==d['row_count']==len(d['rows'])
    # Check rows in order and compare exact term multisets after sorting.  GF(2)
    # rows must not contain duplicate monomial masks.
    for got,(family,edges,w,u,side,v) in zip(d['rows'],expected):
        assert got['family']==family and got['side']==side and got['vertex']==v
        assert got['edges']==edges
        if w is not None:
            assert got['w']==w and got['u']==u
            expected_terms=dict(ext_rows(side,v,edges,w,u))[family]
        else:
            assert 'w' not in got and 'u' not in got
            a,b,c,e=edges; e2=[mask(a,b),mask(a,c),mask(a,e),mask(b,c),mask(b,e),mask(c,e)]
            expected_terms=[mask(a),mask(b),mask(c),mask(e)] if family=='weight2_e1_zero' else [0]+e2
            assert got['terms']==expected_terms
        assert len(got['terms'])==len(set(got['terms']))
        assert all(0<=m<(1<<d['variable_count']) for m in got['terms'])
    return {'path':path,'r':r,'variables':d['variable_count'],'rows':len(d['rows']),'extensions':len(alloc),'status':'PASS'}

if __name__=='__main__':
    paths=sys.argv[1:] or [f'coordination/weight14_extension_r{r}_generators.json' for r in (4,5,6)]
    for p in paths: print(json.dumps(validate(p),sort_keys=True))
