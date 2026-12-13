#!/usr/bin/env python3
"""CP333 candidate for q80 Cover: direct relation rows and separate audit units.
Use only after common Base/Coeff source assembly. Not kernel-certified.
Original coverage statement unchanged; diagnostic names are not original targets.
"""
from pathlib import Path
from collections import Counter
import json,re,sys,hashlib
w=Path(sys.argv[1]); archive=Path(sys.argv[2]); b=int(sys.argv[3])
assert b in (0,1)
d=w/'PathUAM'; root=w/'PathUAM.lean'; audit=w/'audit-targets.txt'
q=80
c,=[x for x in json.loads((archive/'checkpoint-223/finite-reconstruction.json').read_text())['cases'] if (x['q'],x['b'])==(q,b)]
g,=[x for x in json.loads((archive/'checkpoint-229/exact-gap-moments.json').read_text())['cases'] if (x['q'],x['b'])==(q,b)]
n=c['n']; rs=[[0]*n]+c['relations']
assert (n,len(rs))==((20,41) if b==0 else (19,25))
vec=lambda v:'!['+','.join(map(str,v))+']'
stem=f'PathEvenFiniteGapQ80B{b}Cover'; sector=f'q80_b{b}'
ns='PathUAM.EvenFiniteInteger.Certificates.'+sector
p=d/(stem+'.lean'); base=d/(f'PathEvenFiniteGapQ80B{b}Base.lean')
assert ('def literalList : List (Fin '+str(n)+' → ℤ) := [\n  '+',\n  '.join(map(vec,rs))+']') in base.read_text()
# Independent enumeration of exactly the candidate used keys.
table={tuple(x['pattern']) for x in g['coefficients']}
marks=[[]]
for i in range(n):
    marks.extend([[(i,2)],[(i,1)]])
    for j in range(i+1,n):
        marks.extend([[(i,1),(j,1)],[(i,1),(j,-1)]])
keys=set(); feasible=0
for v in rs:
    for mark in marks:
        u=v.copy()
        for i,x in mark: u[i]-=x
        k=tuple(sorted(abs(x) for x in u if x))
        if sum(k)<=8:
            feasible+=1
            assert k in table
            keys.add(k)
assert keys==table and len(keys)==17
assert feasible==(4389 if b==0 else 2982)
s=p.read_text(); opts='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'
old=opts+'theorem coverage : usedKeys literalR ⊆ keys := by\n  decide +kernel'
assert s.count(old)==1
head,tail=s.split(old)
assert tail.strip().startswith('end '+sector)
pat=r'^#print axioms (\S+)[ \t]*$'; imp=r'^import PathUAM\.(\w+)[ \t]*$'
assert re.findall(pat,s,re.M)==[ns+'.coverage']
head+='set_option linter.constructorNameAsVariable false\n\n'
def add_imports(t,mods):
    i=list(re.finditer(imp,t,re.M))[-1].end()
    return t[:i]+''.join('\nimport PathUAM.'+m for m in mods)+t[i:]
def finish(t,names):
    return t.rstrip()+'\n\nend '+sector+'\nend PathUAM.EvenFiniteInteger.Certificates\n'+''.join('#print axioms '+ns+'.'+x+'\n' for x in names)
rowdef=f'''abbrev cp333Row (c : Fin {n} → ℤ) : Prop :=
  (OddMoments.weight ((0 : Fin {n} → ℤ)-c)≤8 →
    key ((0 : Fin {n} → ℤ)-c)∈keys) ∧
  ∀ x : EvenCorrection.Mark {n},
    OddMoments.weight (EvenMarks.code x-c)≤8 →
    key (EvenMarks.code x-c)∈keys

'''
blocksize=4
mods=[stem+'Rows'+str(j).zfill(2) for j in range((len(rs)+blocksize-1)//blocksize)]
new={}
for j,m in enumerate(mods):
    names=[]; rows=[]
    for i in range(j*blocksize,min((j+1)*blocksize,len(rs))):
        name='cp333_row_'+str(i); names.append(name)
        rows.append(opts+f'theorem {name} : cp333Row {vec(rs[i])} := by\n  decide +kernel\n\n')
    h=head+rowdef if j==0 else add_imports(head,[mods[0]])
    new[m]=finish(h+''.join(rows),names)
aggregate=opts+'''private theorem cp333_all (c : Fin '''+str(n)+''' → ℤ) (hc : c ∈ literalList) : cp333Row c := by
  simp only [literalList, List.mem_cons, List.not_mem_nil, or_false] at hc
'''+''.join(f'  rcases hc with rfl | hc\n  · exact cp333_row_{i}\n' for i in range(len(rs)-1))+f'  rcases hc with rfl\n  exact cp333_row_{len(rs)-1}\n\n'
final=opts+f'''theorem coverage : usedKeys literalR ⊆ keys := by
  intro k hk
  unfold usedKeys at hk
  obtain ⟨⟨v,c⟩,hp,rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨hp,hw⟩ := Finset.mem_filter.mp hp
  obtain ⟨hv,hc⟩ := Finset.mem_product.mp hp
  change c ∈ (literalList : Multiset (Fin {n} → ℤ)) at hc
  have hcl : c ∈ literalList := by simpa only [Multiset.mem_coe] using hc
  have hr := cp333_all c hcl
  unfold markVectors at hv
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact hr.1 hw
  · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hv
    exact hr.2 x hw'''
updated=add_imports(head,mods)+aggregate+final+tail
assert re.findall(pat,updated,re.M)==re.findall(pat,s,re.M)
oldrows=[tuple(l.split()) for l in audit.read_text().splitlines() if l.strip()]
oldroot=root.read_text()
extra=[(m,t) for m,src in new.items() for t in re.findall(pat,src,re.M)]
assert len(extra)==len(rs)
assert len(set(t for _,t in oldrows+extra))==len(oldrows)+len(extra)
assert not any((d/(m+'.lean')).exists() for m in new)
guard=r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s'
assert all(not re.search(guard,t,re.M) for t in [updated,*new.values()])
basehash=hashlib.sha256(base.read_bytes()).hexdigest()
for m,t in new.items(): (d/(m+'.lean')).write_text(t)
p.write_text(updated)
root.write_text(add_imports(oldroot,mods).rstrip()+'\n'+''.join('#print axioms '+t+'\n' for _,t in extra))
audit.write_text(''.join(m+' '+t+'\n' for m,t in oldrows+extra))
assert set(re.findall(imp,root.read_text(),re.M))=={f.stem for f in d.glob('*.lean')}=={m for m,t in oldrows+extra}
assert Counter(re.findall(pat,root.read_text(),re.M))==Counter(re.findall(pat,oldroot,re.M))+Counter(t for _,t in extra)
assert hashlib.sha256(base.read_bytes()).hexdigest()==basehash
print('CP333 candidate',sector,len(mods),'coverage row modules;',len(extra),'diagnostic names; feasible pairs',feasible)
