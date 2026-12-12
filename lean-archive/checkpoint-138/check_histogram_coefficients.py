#!/usr/bin/env python3
"""Exact symbolic histogram recurrence for DP III §§3,5.
All coefficients are integers in the dimension N; no interpolation or float.
The recurrence uses 2*cos terms, so the trial is scaled by 4*N**4.
"""
from collections import Counter
from functools import lru_cache
from itertools import product, combinations
import sympy as s
N=s.Symbol('N')
Z=s.Poly(0,N,domain=s.ZZ); ONE=s.Poly(1,N,domain=s.ZZ); NP=s.Poly(N,N,domain=s.ZZ)
def pattern(v):return tuple(sorted(abs(x) for x in v if x))
def replace(p,k,l):
    q=list(p)
    if k:q.remove(k)
    if l:q.append(l)
    return tuple(sorted(q))
@lru_cache(None)
def read(b,word,p):
    # scaled word: first harmonic has constant b; second has zero.
    if not word:return Z if p else ONE
    d,*tail=word; tail=tuple(tail)
    if sum(p)>sum(word):return Z
    r=read(b,tail,p)*b if d==1 else Z
    counts=Counter(p);counts[0]=NP-len(p)
    for k,m in counts.items():
        r += m*(read(b,tail,replace(p,k,k+d))+read(b,tail,replace(p,k,abs(k-d))))
    return r
words=[(),(1,1),(1,1,1,1),(2,)]
amp=[20000*NP**2,-3707*NP,127*ONE,-1336*NP]
@lru_cache(None)
def numerator(b,p):
    return sum((amp[i]*amp[j]*read(b,words[i]+words[j],p) for i in range(4) for j in range(4)),Z)
def abs_coeff(p):return s.Poly.from_dict({k:abs(v) for k,v in p.terms()},N,domain=s.ZZ)
def mark_counts(p):
    """Exact integer-valued polynomial counts of all signed shifts of l1 <=2."""
    l=len(p);c=list(p)+[0,0];out=Counter({p:ONE})
    def put(v,mult):
        u=c.copy()
        for i,x in v:u[i]-=x
        key=pattern(u);out[key]+=mult
    for i in range(l+1):
        for a in (-2,-1,1,2):put([(i,a)],ONE if i<l else NP-l)
    # use QQ here: unordered two outside coordinates
    for i,j in combinations(range(l+2),2):
        if j==l+1 and i!=l:continue
        mult=ONE if j<l else NP-l if i<l else (NP-l)*(NP-l-1)*s.Rational(1,2)
        for a,b in product((-1,1),repeat=2):put([(i,a),(j,b)],mult)
    assert s.expand(sum(v.as_expr() for v in out.values())-(1+2*N*(N+1)))==0
    return out
patterns=[(1,)*i for i in (5,7,8,9,10)]+[(2,)*5,(1,)*8+(2,)]
expected=[
 [549974040*N**2+4435175280*N-5961278400,1493946720*N+6828373440,11178357120*N-4552248960,5852891520,29264457600,1016127000,14957389440],
 [3116253960*N**2+9348825600*N-28912200240,11178357120*N-8454176640,11178357120*N-8454176640,29264457600,29264457600,1016127000,14957389440]]
expectedMoments=[
 [243409548*N**4-9501470*N**3+22683724*N**2-37257990*N,-75416824*N**3-76857488*N**2+239386872*N-514837680,-75410332*N**3-31567156*N**2+87726774*N-102967536,0],
 [243409548*N**4-47209882*N**3+26186325*N**2-7941564*N+16129,-75416824*N**3-27383060*N**2+162609276*N-242967256,-75410332*N**3-996966*N**2+50769520*N-37032184,-75416824*N**3-22557536*N**2+128819148*N-115483640]]
if __name__=='__main__':
    for b in (0,1):
        for i,p in enumerate([(),(1,1),(2,),(1,)]):
            assert numerator(b,p).as_expr()==expectedMoments[b][i],(b,p,numerator(b,p))
        for i,p in enumerate(patterns):
            terms=mark_counts(p)
            poly=sum((m*abs_coeff(numerator(b,u)) for u,m in terms.items()),Z)
            assert s.expand(poly.as_expr()-expected[b][i])==0,(b,i,poly,expected[b][i])
            print('bias',b,'pattern',p,'shift classes',len(terms),'envelope numerator',poly.as_expr(),flush=True)
    print('PASS 8 moment polynomials + 14 full signed cost envelopes (symbolic histogram recurrence)')
    # direct Laurent multiplication: entirely independent from the recurrence
    import sys
    from pathlib import Path
    if len(sys.argv)>1:
        ns={};exec(Path(sys.argv[1]).read_text().split('cases=marks=relations=0')[0],ns)
        checks=0
        for n in (2,3,4,5):
            for b in (0,1):
                F,_=ns['coeffs'](n,b)
                for v in ns['ball'](n,8):
                    assert numerator(b,pattern(v)).eval(n)==F.get(v,0),(n,b,v)
                    checks+=1
        print('PASS',checks,'independent Laurent coefficient comparisons, including absent terms')
