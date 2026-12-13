#!/usr/bin/env python3
"""Exact signed-gap check of the frozen CP223 relation vectors.
Independent arithmetic only: completeness is a separate Lean obligation.
Compares against CP229 data, using arbitrary precision integers.
"""
from pathlib import Path
from functools import lru_cache
from itertools import product,combinations
from collections import Counter
import json
here=Path(__file__).resolve().parent
cases=json.loads((here.parent/'checkpoint-223/finite-reconstruction.json').read_text())['cases']
expected={(c['q'],c['b']):c for c in json.loads((here/'exact-gap-moments.json').read_text())['cases']}
words=((),(1,1),(1,1,1,1),(2,))
def evaluate(c):
    q,b,n=c['q'],c['b'],c['n']
    def norm(a):return tuple(sorted(abs(x) for x in a if x))
    @lru_cache(None)
    def read(w,p):
        if sum(p)>sum(w):return 0
        if not w:return int(not p)
        d,*tail=w;tail=tuple(tail)
        out=b*read(tail,p) if d==1 else 0
        for x,m in Counter(p).items():
            t=list(p);t.remove(x)
            out+=m*(read(tail,norm(t+[x+d]))+read(tail,norm(t+[x-d])))
        if len(p)<n:out+=2*(n-len(p))*read(tail,norm(p+(d,)))
        return out
    amp=(20000*n*n,-3707*n,127,-1336*n)
    @lru_cache(None)
    def coeff(p):
        if sum(p)>8:return 0
        return sum(amp[i]*amp[j]*read(words[i]+words[j],p)
            for i,j in product(range(4),repeat=2))
    R=[[0]*n]+c['relations']
    U=coeff((1,1));T=-(q-1)*U
    def moment(shifts):
        s=0
        for v in R:
            a=v.copy()
            for i,d in shifts:a[i]-=d
            s+=coeff(norm(a))
        return s
    mass=moment([])
    counts=Counter({('zero',mass):1})
    mark_error=0
    def mark(kind,shifts,target):
        nonlocal mark_error
        m=moment(shifts)
        counts[kind,m]+=1
        mark_error+=abs(target-m)
    for i in range(n):
        mark('double',[(i,2)],U)
        mark('single',[(i,1)],b*U)
    for i,j in combinations(range(n),2):
        mark('sum',[(i,1),(j,1)],U)
        mark('diff',[(i,1),(j,-1)],U)
    e=expected[q,b]
    assert counts==Counter({(x['type'],int(x['value'])):x['count'] for x in e['markGroups']})
    gap=T-mass-2*mark_error
    assert gap==int(e['gap'])>0
    assert mass==int(e['mass']) and T==int(e['T'])
    assert U==int(e['targetU']) and mark_error==int(e['markError'])
    assert sum(counts.values())==1+n*(n+1)
    return gap,4*n**4
if __name__=='__main__':
    for c in cases:
        gap,scale=evaluate(c)
        print(c['q'],c['b'],gap,scale,flush=True)
    print('PASS all 26 exact signed gaps; no Lean certification')
