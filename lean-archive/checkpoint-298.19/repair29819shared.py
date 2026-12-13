#!/usr/bin/env python3
"""Unify CP232 literal relation cache across CP298.5 split modules.

Run after split and coefficient generator. CP298.5 copied the entire
pre-keys header, including private literalList/literalR/relation_eq,
into every file. Different private constants force concrete defeq.
Make them shared in the Base module; remove identical duplicate headers.
Keep original named theorem statements (same relation set) and audit names.
"""
from pathlib import Path
import json,re,sys
w=Path(sys.argv[1]);q,b=map(int,sys.argv[2:4]);assert b in (0,1)
stem=f'PathEvenFiniteGapQ{q}B{b}'
ps={k:w/'PathUAM'/(stem+k+'.lean') for k in ('Base','Coeff','Cover','Pos','')}
old={k:p.read_text() for k,p in ps.items()}
base=old['Base']
start=base.index(f'namespace q{q}_b{b}\n')+len(f'namespace q{q}_b{b}\n')
end=base.index('def keys :',start)
shared=base[start:end]
assert shared.count('private def literalList :')==1
assert shared.count('private def literalR :')==1
assert shared.count('private theorem relation_eq :')==1
assert len(re.findall(r'(?m)^private (?:def|theorem) ',shared))==3
pub=shared.replace('private def literalList :','def literalList :').replace('private def literalR :','def literalR :').replace('private theorem relation_eq :','theorem relation_eq :')
assert pub.replace('def literalList :','private def literalList :').replace('def literalR :','private def literalR :').replace('theorem relation_eq :','private theorem relation_eq :')==shared
new={'Base':base[:start]+pub+base[end:]}
for k in ('Coeff','Cover','Pos',''):
    s=old[k]
    assert s.count(shared)==1,(k,'duplicate cache header mismatch')
    assert f'import PathUAM.{stem}Base\n' in s
    new[k]=s.replace(shared,'\n',1)
    assert new[k].count('private def literalR :')==0
here=Path(__file__).resolve().parent.parent
c,=[c for c in json.loads((here/'checkpoint-223/finite-reconstruction.json').read_text())['cases'] if (c['q'],c['b'])==(q,b)]
g,=[g for g in json.loads((here/'checkpoint-229/exact-gap-moments.json').read_text())['cases'] if (g['q'],g['b'])==(q,b)]
n=c['n'];m=q//2-1;N=q-1;U=int(g['targetU']);bias=str(bool(b)).lower();par=str(bool(c['indices'][0]%2)).lower()
R=f'PathUAM.EvenFinitePrune.{"Pilot" if q in (20,28) else "Concrete"}.q{q}_b{b}.R'
s=new['']
v=f'theorem valid : TableValid {bias} literalR lookup := by\n  intro k hk\n  exact checked_coefficients k (coverage hk)'
h=f'''theorem positive_gap :
    0<finiteGap (sectorBias {m} {par}) (2*({m}:ℝ)+1) {R} := by
  rw [relation_eq]
  have h := finiteGap_of_table {bias} {N} ({U}) literalR lookup
    (by decide) (by decide) target_checked valid positive_integer
  simpa [sectorBias] using h'''
assert s.count(v)==1,(q,b,'valid',s[s.index('theorem valid :'):s.index('theorem valid :')+260])
assert s.count(h)==1,(q,b,'positive_gap',s[s.index('theorem positive_gap :'):s.index('theorem positive_gap :')+500])
opts='set_option maxRecDepth 10000 in\nset_option maxHeartbeats 2000000 in\n'
v2=f'''attribute [local irreducible] literalR lookup keys

{opts}theorem valid : TableValid {bias} literalR lookup := by
  intro k hk
  have hmem : k ∈ keys := coverage hk
  exact checked_coefficients k hmem'''
h2=f'''{opts}theorem positive_gap :
    0<finiteGap (sectorBias {m} {par}) (2*({m}:ℝ)+1) {R} := by
  rw [relation_eq]
  have hb : sectorBias {m} {par} = {bias} := by decide
  have hN : (2*({m}:ℝ)+1) = (({N}:ℤ):ℝ) := by norm_num
  rw [hb,hN]
  exact finiteGap_of_table (n := {n}) {bias} {N} ({U}) literalR lookup
    (by decide) (by decide) target_checked valid positive_integer'''
new['']=s.replace(v,v2).replace(h,h2)
assert new[''].replace(v2,v).replace(h2,h)==s
for k,t in new.items():
    assert re.findall(r'^#print axioms (\S+)',old[k],re.M)==re.findall(r'^#print axioms (\S+)',t,re.M)
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
for k,t in new.items():ps[k].write_text(t)
print('CP298.19',q,b,'one shared literal relation cache; four identical copies removed; exact theorem inventory retained')
