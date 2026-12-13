#!/usr/bin/env python3
"""Independent integer replay and cost profile; NOT a Lean proof.
Uses only the already archived reconstruction and coefficient tables.
"""
from pathlib import Path
import json
base=Path(__file__).resolve().parents[1]
cases=json.loads((base/'checkpoint-223/finite-reconstruction.json').read_text())['cases']
gaps={(g['q'],g['b']):g for g in json.loads((base/'checkpoint-229/exact-gap-moments.json').read_text())['cases']}
assert len(cases)==len(gaps)==26
rows=[]
for c in cases:
    q,b,n=c['q'],c['b'],c['n']
    g=gaps[q,b]
    z=[0]*n
    R=[z]+c['relations']
    assert len(set(map(tuple,R)))==len(R)
    marks=[]
    for i in range(n):
        v=z.copy();v[i]=2;marks.append(('double',v))
        v=z.copy();v[i]=1;marks.append(('single',v))
        for j in range(i+1,n):
            v=z.copy();v[i]=v[j]=1;marks.append(('sum',v))
            v=z.copy();v[i]=1;v[j]=-1;marks.append(('diff',v))
    coeff={tuple(e['pattern']):int(e['value']) for e in g['coefficients']}
    used=set()
    counts=[0,0]
    def moment(v):
        result=0
        for r in R:
            key=tuple(sorted(abs(x-y) for x,y in zip(v,r) if x!=y))
            if sum(key)>8:
                counts[1]+=1
                continue
            counts[0]+=1
            used.add(key)
            result+=coeff[key]
        return result
    U=int(g['targetU'])
    mass=moment(z)
    err=sum(abs((0 if typ=='single' and b==0 else U)-moment(v)) for typ,v in marks)
    gap=-(q-1)*U-mass-2*err
    assert (mass,err,gap)==tuple(int(g[k]) for k in ('mass','markError','gap'))
    assert gap>0
    assert len(marks)==n*(n+1)
    assert sum(counts)==(len(marks)+1)*len(R)
    rows.append(dict(q=q,b=b,n=n,relations=len(R),marks=len(marks),
        checks=sum(counts),lookups=counts[0],skips=counts[1],keys=len(used)))
print(json.dumps({'sectors':rows,'totals':{k:sum(r[k] for r in rows)
    for k in ('checks','lookups','skips','keys')}},indent=2))
