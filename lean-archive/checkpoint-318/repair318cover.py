#!/usr/bin/env python3
"""CP318: direct relation-by-relation Cover proof for an interrupted sector.
Retain original coverage statement. Do not construct markVectors x R or
deduplicate a giant finite image during kernel reduction.
"""
from pathlib import Path
import json,re,sys
w=Path(sys.argv[1]);archive=Path(sys.argv[2]);q,b=map(int,sys.argv[3:5])
assert (q,b)==(70,0), 'single pilot'
c,=[x for x in json.loads((archive/'checkpoint-223/finite-reconstruction.json').read_text())['cases'] if (x['q'],x['b'])==(q,b)]
n=c['n'];rs=[[0]*n]+c['relations']
assert n==17 and len(rs)==73
vec=lambda v:'!['+','.join(map(str,v))+']'
p=w/'PathUAM'/f'PathEvenFiniteGapQ{q}B{b}Cover.lean'
base=w/'PathUAM'/f'PathEvenFiniteGapQ{q}B{b}Base.lean'
s=p.read_text()
assert ('def literalList : List (Fin 17 → ℤ) := [\n  '+',\n  '.join(map(vec,rs))+']') in base.read_text()
opts='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'
old=opts+'''theorem coverage : usedKeys literalR ⊆ keys := by
  decide +kernel'''
assert s.count(old)==1
parts=['''private abbrev cp318Row (c : Fin 17 → ℤ) : Prop :=
  (OddMoments.weight ((0 : Fin 17 → ℤ)-c)≤8 →
    key ((0 : Fin 17 → ℤ)-c)∈keys) ∧
  ∀ x : EvenCorrection.Mark 17,
    OddMoments.weight (EvenMarks.code x-c)≤8 →
    key (EvenMarks.code x-c)∈keys
''']
for i,v in enumerate(rs):
    parts.append(opts+f'''private theorem cp318_row_{i} : cp318Row {vec(v)} := by
  decide +kernel
''')
parts.append(opts+'''private theorem cp318_all (c : Fin 17 → ℤ) (hc : c ∈ literalList) : cp318Row c := by
  simp only [literalList, List.mem_cons, List.not_mem_nil, or_false] at hc
'''+''.join(f'  rcases hc with rfl | hc\n  · exact cp318_row_{i}\n' for i in range(len(rs)-1))+f'  rcases hc with rfl\n  exact cp318_row_{len(rs)-1}\n')
parts.append(opts+'''theorem coverage : usedKeys literalR ⊆ keys := by
  intro k hk
  unfold usedKeys at hk
  obtain ⟨⟨v,c⟩,hp,rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨hp,hw⟩ := Finset.mem_filter.mp hp
  obtain ⟨hv,hc⟩ := Finset.mem_product.mp hp
  change c ∈ (literalList : Multiset (Fin 17 → ℤ)) at hc
  have hcl : c ∈ literalList := by simpa only [Multiset.mem_coe] using hc
  have hr := cp318_all c hcl
  unfold markVectors at hv
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact hr.1 hw
  · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hv
    exact hr.2 x hw''')
t=s.replace(old,'\n'.join(parts),1)
assert re.findall(r'^#print axioms (\S+)',s,re.M)==re.findall(r'^#print axioms (\S+)',t,re.M)
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
assert len(re.findall(r'^private theorem cp318_row_\d+ :',t,re.M))==73
p.write_text(t)
print('CP318: 73 direct relation rows; unchanged coverage target; no Lean certification')
