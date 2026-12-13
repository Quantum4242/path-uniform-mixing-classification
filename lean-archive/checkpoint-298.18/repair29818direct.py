#!/usr/bin/env python3
"""Avoid unfolding large concrete tables when combining already proved lemmas.
Apply after CP298.5 split and coefficient overlay, before limit-only repair.
Preserve both public statements and audit names. Candidate performance fix.
"""
from pathlib import Path
import re,sys,json
w=Path(sys.argv[1]);q,b=map(int,sys.argv[2:4])
assert b in (0,1)
here=Path(__file__).resolve().parent.parent
c,=[c for c in json.loads((here/'checkpoint-223/finite-reconstruction.json').read_text())['cases'] if (c['q'],c['b'])==(q,b)]
g,=[g for g in json.loads((here/'checkpoint-229/exact-gap-moments.json').read_text())['cases'] if (g['q'],g['b'])==(q,b)]
n=c['n'];m=q//2-1;N=q-1;U=int(g['targetU']);bias=str(bool(b)).lower();par=str(bool(c['indices'][0]%2)).lower()
R=f'PathUAM.EvenFinitePrune.{"Pilot" if q in (20,28) else "Concrete"}.q{q}_b{b}.R'
p=w/'PathUAM'/f'PathEvenFiniteGapQ{q}B{b}.lean'
s=p.read_text()
v=f'theorem valid : TableValid {bias} {R} lookup := by\n  intro k hk\n  exact checked_coefficients k (coverage hk)'
h=f'''theorem positive_gap :
    0<finiteGap (sectorBias {m} {par}) (2*({m}:ℝ)+1) {R} := by
  have h := finiteGap_of_table {bias} {N} ({U}) {R} lookup
    (by decide) (by decide) target_checked valid positive_integer
  simpa [sectorBias] using h'''
assert s.count(v)==1 and s.count(h)==1
# No simplification of the entire inequality, and no unfolding of R/lookup/keys.
# Small numeric obligations are solved separately from the large expressions.
opts='set_option maxRecDepth 10000 in\nset_option maxHeartbeats 2000000 in\n'
v2=f'''attribute [local irreducible] {R} lookup keys

{opts}theorem valid : TableValid {bias} {R} lookup := by
  intro k hk
  have hmem : k ∈ keys := coverage hk
  exact checked_coefficients k hmem'''
h2=f'''{opts}theorem positive_gap :
    0<finiteGap (sectorBias {m} {par}) (2*({m}:ℝ)+1) {R} := by
  have hb : sectorBias {m} {par} = {bias} := by decide
  have hN : (2*({m}:ℝ)+1) = (({N}:ℤ):ℝ) := by norm_num
  rw [hb,hN]
  exact finiteGap_of_table (n := {n}) {bias} {N} ({U}) {R} lookup
    (by decide) (by decide) target_checked valid positive_integer'''
t=s.replace(v,v2).replace(h,h2)
assert t.replace(v2,v).replace(h2,h)==s
assert re.findall(r'^#print axioms (\S+)',s,re.M)==re.findall(r'^#print axioms (\S+)',t,re.M)
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
p.write_text(t)
print('CP298.18',q,b,'direct typed assembly; local irreducibility; bounded heartbeats; original statements preserved')
