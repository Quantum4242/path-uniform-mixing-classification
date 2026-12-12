#!/usr/bin/env python3
"""Independent exact check of constructive matching by magnitude fibers."""
from collections import defaultdict, Counter
from itertools import product
from random import Random


def match(u,v):
    buckets=defaultdict(list)
    for j,x in enumerate(v): buckets[abs(x)].append(j)
    perm=[buckets[abs(x)].pop() for x in u]
    signs=[1 if v[j]==x else -1 for x,j in zip(u,perm)]
    assert sorted(perm)==list(range(len(u)))
    assert tuple(s*v[j] for s,j in zip(signs,perm))==tuple(u)
    return perm,signs

rng=Random(136)
count=0
for n in range(7):
    for v in product(range(-2,3),repeat=n):
        canonical=tuple(sorted(map(abs,v)))
        match(v,canonical); count+=1
print('PASS exhaustive matching:',count,'vectors in dimensions 0..6')
patterns=[(5,0),(7,0),(8,0),(9,0),(10,0),(0,5),(8,1)]
count=0
for n in (10,17,35,64):
    for ones,twos in patterns:
        canonical=[1]*ones+[2]*twos+[0]*(n-ones-twos)
        assert Counter(canonical)[1]==ones and Counter(canonical)[2]==twos
        for _ in range(64):
            v=canonical.copy();rng.shuffle(v);v=[x*rng.choice((-1,1)) for x in v]
            assert Counter(map(abs,v))==Counter(canonical)
            match(v,canonical);count+=1
print('PASS seven pattern matching:',count,'signed permutations in dimensions 10,17,35,64')
