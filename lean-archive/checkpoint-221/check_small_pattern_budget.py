#!/usr/bin/env python3
"""Reproduce CP221's exact signed-pattern bound from the original frozen log.

The log counts are data, not a certificate of completeness. The integer
histogram recurrence is the scaledRead/numerator recursion from the Lean
source; no floating-point operations are used. Compare exact scaled
triangle slack against zero. This is independent arithmetic, not Lean.
"""
from functools import lru_cache
from itertools import combinations,product
from pathlib import Path
import re,sys
WORDS=((),(1,1),(1,1,1,1),(2,))
def eval_case(n,b,N,patterns):
    def norm(v): return tuple(sorted(abs(x) for x in v if x))
    @lru_cache(None)
    def rd(w,a):
        if sum(a)>sum(w):return 0
        if not w:return int(not a)
        d,*tail=w; tail=tuple(tail)
        out=b*rd(tail,a) if d==1 else 0
        for x in set(a):
            t=list(a);t.remove(x)
            out+=a.count(x)*(rd(tail,norm(t+[x+d]))+rd(tail,norm(t+[x-d])))
        if len(a)<n:out+=2*(n-len(a))*rd(tail,norm(a+(d,)))
        return out
    A=(20000*n*n,-3707*n,127,-1336*n)
    @lru_cache(None)
    def coeff(a):
        if sum(a)>8:return 0
        return sum(A[i]*A[j]*rd(WORDS[i]+WORDS[j],a) for i,j in product(range(4),repeat=2))
    def cost(p):
        a=list(p)+[0]*(n-len(p));out=abs(coeff(norm(a)))
        for i,d in product(range(n),(-2,-1,1,2)):
            v=a.copy();v[i]+=d;out+=abs(coeff(norm(v)))
        for i,j in combinations(range(n),2):
            for x,y in product((-1,1),repeat=2):
                v=a.copy();v[i]+=x;v[j]+=y;out+=abs(coeff(norm(v)))
        return out
    Z,U,D,W=(coeff(p) for p in ((),(1,1),(2,),(1,)))
    base=-N*U-Z-2*n*(abs(U-D)+abs(b*U-W))
    err=sum(c*cost(p) for p,c in patterns)
    return base-err,4*n**4
def main(path):
    rows=[]
    for line in path.read_text().splitlines():
        m=re.match(r'^(\d+) ([01]) (\d+) (\d+) patterns \{(.*?)\} separate_margin',line)
        if not m:continue
        q,b,n,count=map(int,m.groups()[:4])
        patterns=[(tuple(map(int,p.replace(',',' ').split())),int(c)) for p,c in
            re.findall(r'\(([\d, ]+)\): (\d+)',m[5])]
        assert sum(c for p,c in patterns)==count
        margin,den=eval_case(n,b,q-1,patterns)
        rows.append((q,b,margin,den))
        print(q,b,n,count,margin,den,'PASS' if margin>0 else 'EXACT_GAP_NEEDED')
    assert len(rows)==26
    assert [(q,b) for q,b,m,d in rows if m<=0]==[(20,0),(50,1),(70,1)]
    print('23/26 positive signed-pattern margins; 3 require the exact signed gap.')
if __name__=='__main__':
    main(Path(sys.argv[1]) if len(sys.argv)>1 else Path('records/small-density.log'))
