#!/usr/bin/env python3
"""Exact multiset comparison of histogram grouping with all signed shifts."""
from collections import Counter
from itertools import product, combinations
from random import Random

def pat(v): return tuple(sorted(abs(x) for x in v if x))
def step(p,k,l):
    a=list(p)
    if k:a.remove(k)
    if l:a.append(l)
    return tuple(sorted(a))
def direct(v):
    p=pat(v); s=Counter({p:1}); t=Counter()
    for i in range(len(v)):
        for d in (-2,-1,1,2):
            u=list(v);u[i]+=d;s[pat(u)]+=1
    for i,j in combinations(range(len(v)),2):
        for a,b in product((-1,1),repeat=2):
            u=list(v);u[i]+=a;u[j]+=b;t[pat(u)]+=1
    return s,t

def grouped(v):
    p=pat(v);h=Counter(map(abs,v));s=Counter({p:1});t=Counter()
    for k,m in h.items():
        for d in (1,2):
            for a in (k+d,abs(k-d)):s[step(p,k,a)]+=m
        for l,r in h.items():
            c=m*(r-(k==l))
            if not c:continue
            for a in (k+1,abs(k-1)):
                for b in (l+1,abs(l-1)):t[step(step(p,k,a),l,b)]+=c
    assert all(c%2==0 for c in t.values())
    return s,Counter({u:c//2 for u,c in t.items()})

def check(v):
    a,b=direct(v);c,d=grouped(v)
    assert a==c and b==d,(v,a,c,b,d)
    n=len(v);assert sum(a.values())==1+4*n
    assert sum(b.values())==2*n*(n-1)
    return sum(a.values())+sum(b.values())

if __name__=='__main__':
    count=shifts=0
    for n in range(6):
        for v in product(range(-2,3),repeat=n):
            shifts+=check(v);count+=1
    print('PASS exhaustive vectors:',count,'actual signed shifts:',shifts)
    rng=Random(145);count=shifts=0
    for n in (10,17,35,64):
        for a,b in ((5,0),(7,0),(8,0),(9,0),(10,0),(0,5),(8,1)):
            for _ in range(8):
                v=[1]*a+[2]*b+[0]*(n-a-b);rng.shuffle(v);v=[x*rng.choice((-1,1)) for x in v]
                shifts+=check(v);count+=1
    print('PASS seven pattern signed permutations:',count,'actual signed shifts:',shifts)
