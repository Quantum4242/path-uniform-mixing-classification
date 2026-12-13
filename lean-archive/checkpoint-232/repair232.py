#!/usr/bin/env python3
"""CP232 freeze the concrete relation set once before finite gap checks.

Applied after merge230. Every explicit list is compared in the kernel
with the full certified relation search (or pilot list). This is not a
replacement of the completeness theorem with a data assumption.
Use a single private equality per sector; public audit inventory stays
unchanged. Private equality is in the dependency closure of positive_gap.
"""
from pathlib import Path
import json,re,sys
w=Path(sys.argv[1])/'PathUAM'
here=Path(__file__).resolve().parent
data=json.loads((here.parent/'checkpoint-223/finite-reconstruction.json').read_text())['cases']
def vec(v):return '!['+','.join(map(str,v))+']'
def namespace(q,b):
    return f'PathUAM.EvenFinitePrune.{"Pilot" if q in (20,28) else "Concrete"}.q{q}_b{b}'
npatched=0
for p in sorted(w.glob('PathEvenFiniteGapCases*.lean')):
    s=p.read_text();old=s
    for c in data:
        q,b,n=c['q'],c['b'],c['n']
        name=f'q{q}_b{b}'
        start=f'namespace {name}\n'
        end=f'end {name}\n'
        if start not in s:continue
        assert s.count(start)==s.count(end)==1
        a=s.index(start)+len(start);z=s.index(end,a)
        block=s[a:z]
        R=namespace(q,b)+'.R'
        vectors=[[0]*n]+c['relations']
        assert all(len(v)==n and sum(map(abs,v))<=10 for v in vectors)
        assert len({tuple(v) for v in vectors})==len(vectors)
        vlist=',\n  '.join(vec(v) for v in vectors)
        literal=f'''
private def literalList : List (Fin {n} → ℤ) := [
  {vlist}]

private def literalR : Finset (Fin {n} → ℤ) :=
  ⟨(literalList : Multiset (Fin {n} → ℤ)), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relation_eq : {R} = literalR := by
  decide +kernel

'''
        # All expensive computations use the concrete list. The public
        # positive_gap still refers to the original certified search set.
        assert block.count(R)==4,(name,block.count(R))
        block=block.replace(R,'literalR')
        anchor=f'0<finiteGap (sectorBias {q//2-1} '
        assert block.count(anchor)==1
        u=block.index(anchor)
        tail=block[u:]
        assert tail.count('literalR')==2
        tail=tail.replace('literalR := by\n  have h :=','%s := by\n  rw [relation_eq]\n  have h :='%R,1)
        assert 'rw [relation_eq]' in tail
        block=block[:u]+tail
        s=s[:a]+literal+block+s[z:]
        npatched+=1
    assert s!=old
    assert re.findall(r'^#print axioms (\S+)',s,re.M)==re.findall(r'^#print axioms (\S+)',old,re.M)
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',s,re.M)
    p.write_text(s)
    print('PATCH',p.name)
assert npatched==26,npatched
print('PASS CP232: 26 explicit relation caches with equality proof obligations; no new public audit targets')
