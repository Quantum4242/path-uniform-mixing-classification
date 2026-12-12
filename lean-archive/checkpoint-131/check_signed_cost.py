#!/usr/bin/env python3
"""Independent exact full-sign cost regression, after restore.py."""
from pathlib import Path
from itertools import product
import sys
src=Path(sys.argv[1])/'check_even_fourier.py'
exec(src.read_text().split('cases=marks=relations=0')[0])
count=0
for b in (0,1):
    n=5; F,U=coeffs(n,b)
    V=U+[tuple(2*a for a in u) for u in U]+[add(u,v) for i,u in enumerate(U) for j,w in enumerate(U) if i<j for v in (w,neg(w))]
    def half(c): return abs(F.get(neg(c),0))+2*sum(abs(F.get(add(v,neg(c)),0)) for v in V)
    def full(c): return abs(F.get(neg(c),0))+sum(abs(F.get(add(v,neg(c)),0))+abs(F.get(add(neg(v),neg(c)),0)) for v in V)
    rows=[]
    for c in product((-1,1),repeat=n):
        assert 2*full(c)==half(c)+half(neg(c))
        rows.append((half(c),full(c)));count+=1
    assert len({x[1] for x in rows})==1
    assert any(x[0]!=x[1] for x in rows)
    print('bias',b,'scaled full cost',rows[0][1],'half-cost range',min(x[0] for x in rows),max(x[0] for x in rows))
assert count==64
print('PASS',count,'exact signed patterns; full cost identity verified')
