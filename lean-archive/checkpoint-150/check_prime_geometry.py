#!/usr/bin/env python3
"""Independent finite check of the two central residues and prime partner geometry."""
from itertools import combinations
from math import isqrt
def prime(p):return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
cycles=noncentral=intersections=pairs=0
for q in range(4,301,2):
    if q%3==0:continue
    h=q//2
    allc=[]
    for p in range(5,q+1,2):
        if q%p or not prime(p):continue
        g=q//p
        for r in range(g):
            C=set(range(r,q,g))
            R={(-i)%q for i in C}
            assert len(C)==p and R==set(range((-r)%g,q,g))
            assert (C==R)==(r==0 or 2*r==g)
            assert (not C.isdisjoint({0,h}))==(C==R)
            cycles+=1
            if C==R:continue
            assert C.isdisjoint(R)
            assert all(i%2==r%2 for i in C|R)
            S={i for i in C|R if 0<i<h}
            assert len(S)==p
            noncentral+=1
            if r<g-r:pairs+=1
            allc.append((p,C))
    for (p,C),(s,D) in combinations(allc,2):
        if p==s:assert not C&D
        else:assert len(C&D)<=1
        intersections+=1
print("PASS",cycles,"full prime cosets;",noncentral,"noncentral cosets;",pairs,"inverse pairs;",intersections,"distinct-coset intersection checks")
