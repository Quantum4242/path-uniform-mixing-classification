#!/usr/bin/env python3
"""CP295 independent arithmetic and state-space comparison.
This is NOT a Lean proof. Replays all original integer coefficient rows.
The pruning rule must separately be proved against iScaledRead in Lean.
"""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from itertools import product
import json
here=Path(__file__).resolve().parent
cases=json.loads((here.parent/'checkpoint-229/exact-gap-moments.json').read_text())['cases']
words=((),(1,1),(1,1,1,1),(2,))
def profile(c,prune):
    b,n=c['b'],c['n']
    zero=0
    @lru_cache(None)
    def read(w,K,p):
        nonlocal zero
        assert len(p)==n and max(p)<=K
        outside=sum(p)>sum(w)
        zero+=outside
        if outside and prune:return 0
        if not w:return int(not any(p))
        a,*rest=w;rest=tuple(rest)
        t=read(rest,K+a,p) if b and a==1 else 0
        for x,m in Counter(p).items():
            v=list(p);v.remove(x)
            t+=m*(read(rest,K+a,tuple(sorted(v+[x+a])))+
                  read(rest,K+a,tuple(sorted(v+[abs(x-a)]))))
        return t
    amp=(20000*n*n,-3707*n,127,-1336*n)
    for e in c['coefficients']:
        p=tuple(sorted([0]*(n-len(e['pattern']))+e['pattern']))
        v=sum(amp[i]*amp[j]*read(words[i]+words[j],8,p)
              for i,j in product(range(4),repeat=2))
        assert v==int(e['value']),(c['q'],b,p,v)
    return read.cache_info().currsize,zero
unpruned=pruned=retained=0
for c in cases:
    a,z=profile(c,False);b,k=profile(c,True)
    assert b-k==a-z
    unpruned+=a;pruned+=b;retained+=b-k
    print(c['q'],c['b'],a,z,b,k)
assert (unpruned,pruned,retained)==(92233,14435,6443)
print('All coefficient rows match; state counts:',unpruned,pruned,retained)
