#!/usr/bin/env python3
"""Exhaustive independent check of signed mark bijection (n=0..8)."""
from itertools import product, combinations

def signed_marks(n):
    rows = [(0,)*n]
    for i in range(n):
        for value in (-2,-1,1,2):
            rows.append(tuple(value if k==i else 0 for k in range(n)))
    for i,j in combinations(range(n),2):
        for a,b in product((-1,1),repeat=2):
            rows.append(tuple(a if k==i else b if k==j else 0 for k in range(n)))
    return rows

def run():
    total=searched=0
    for n in range(9):
        marks=signed_marks(n)
        ball={v for v in product(range(-2,3),repeat=n) if sum(map(abs,v))<=2}
        assert len(marks)==len(set(marks))==1+2*n*(n+1)
        assert set(marks)==ball
        total+=len(ball); searched+=5**n
        print(f'n={n}: {len(ball)} distinct signed marks, exhaustive coverage PASS')
    print(f'PASS {total} distinct signed marks across 9 dimensions; {searched} integer vectors examined')
if __name__=='__main__':run()
