#!/usr/bin/env python3
"""Exact integer Laurent coefficients, independent of Lean recurrence.
Run with path to archived check_even_fourier.py as argument.
"""
from pathlib import Path
import sys,random
exec(Path(sys.argv[1]).read_text().split('cases=marks=relations=0')[0])
rng=random.Random(134)
checks=costs=0
for n in (2,3,4,5):
 for b in (0,1):
  F,U=coeffs(n,b)
  V=list(ball(n,2)); assert len(V)==1+2*n*(n+1)
  marks=U+[tuple(2*a for a in u) for u in U]+[add(u,v) for i,u in enumerate(U) for j,w in enumerate(U) if i<j for v in (w,neg(w))]
  assert set(V)=={(0,)*n}|set(marks)|{neg(v) for v in marks}
  def cost(c):return sum(abs(F.get(add(v,neg(c)),0)) for v in V)
  for t in range(8):
   e=list(range(n)); rng.shuffle(e); s=[rng.choice((-1,1)) for _ in e]
   def move(v):return tuple(s[i]*v[e[i]] for i in range(n))
   assert set(map(move,V))==set(V)
   for v,a in F.items():
    assert F.get(move(v),0)==a; checks+=1
   for c in ((1,)*n,(2,)*n,tuple(2 if i==0 else 1 for i in range(n)),tuple(rng.randint(-2,2) for _ in range(n))):
    assert cost(move(c))==cost(c);costs+=1
  print('n',n,'bias',b,'support',len(F),'radius-two',len(V),flush=True)
print('PASS',checks,'coefficient checks;',costs,'full signed cost comparisons; radius-two coverage verified for n=2..5')
