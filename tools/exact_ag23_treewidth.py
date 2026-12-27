#!/usr/bin/env python3
"""Exact small-core audit for AG(2,3): treewidth and 2-colouring count."""
from itertools import permutations

CLAUSES=[(0,1,2),(3,4,5),(6,7,8),(0,3,6),(1,4,7),(2,5,8),
         (0,4,8),(1,5,6),(2,3,7),(0,5,7),(1,3,8),(2,4,6)]

def primal():
    a=[0]*9
    for x,y,z in CLAUSES:
        for u,v in ((x,y),(x,z),(y,z)):
            a[u]|=1<<v; a[v]|=1<<u
    return tuple(a)

def width(order):
    a=list(primal()); alive=(1<<9)-1; w=0
    for v in order:
        nb=a[v] & alive & ~(1<<v); w=max(w,nb.bit_count())
        xs=[i for i in range(9) if nb>>i&1]
        for i in xs:
            a[i] |= nb & ~(1<<i)
        alive &= ~(1<<v)
    return w

best=10; witness=None
for order in permutations(range(9)):
    w=width(order)
    if w<best:
        best=w; witness=order

sat=0
for x in range(1<<9):
    if all(not(((x>>a)&1)==((x>>b)&1)==((x>>c)&1)) for a,b,c in CLAUSES):
        sat+=1

print(f"AG23 exact_treewidth={best} witness={witness} sat_colourings={sat} assignments={1<<9}")
assert best==8
assert sat==0
