#!/usr/bin/env python3
"""Freeze the original named audit inventory before diagnostic splits.
Compare it after split/generator integration, before CP298.8 final audit.
Does not compile Lean or assert proof validity.
"""
from pathlib import Path
from collections import Counter
import argparse,hashlib,json,re
p=argparse.ArgumentParser()
p.add_argument('mode',choices=['freeze','compare'])
p.add_argument('workspace',type=Path)
p.add_argument('manifest',type=Path)
a=p.parse_args()
w=a.workspace;d=w/'PathUAM'
sources={f.stem:f for f in d.glob('*.lean')}
root=(w/'PathUAM.lean').read_text(encoding='utf-8-sig')
pat=r'^#print axioms (\S+)[ \t]*$'
imp=r'^import PathUAM\.(\w+)[ \t]*$'
rnames=re.findall(imp,root,re.M)
assert len(rnames)==len(set(rnames)) and set(rnames)==set(sources)
rows=[l.split() for l in (w/'audit-targets.txt').read_text(encoding='utf-8-sig').splitlines() if l.strip()]
assert all(len(x)==2 for x in rows)
owners={t:n for n,t in rows}
assert len(rows)==len(owners)==8552
assert set(owners.values())==set(sources)
root_targets=re.findall(pat,root,re.M)
assert len(root_targets)==len(set(root_targets))==8579
assert set(owners)<=set(root_targets)
for n,f in sources.items():
    s=f.read_text(encoding='utf-8-sig')
    ts=re.findall(pat,s,re.M)
    wanted=[t for m,t in rows if m==n]
    # Legacy source modules use namespace-relative #print names. A
    # unique suffix match is a static inventory check only; the final
    # verifier still demands actual full names from Lean's audit output.
    resolved=[]
    for t in ts:
        candidates=[x for x in wanted if x==t or x.endswith('.'+t)]
        assert len(candidates)==1,(n,'ambiguous or missing printed target',t,candidates)
        resolved.append(candidates[0])
    assert Counter(resolved)==Counter(wanted),(n,'audit ownership mismatch',ts,wanted)
    assert set(re.findall(imp,s,re.M))<=set(sources),(n,'missing import')
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',s,re.M),(n,'forbidden source construct')
deps={n:set(re.findall(imp,f.read_text(encoding='utf-8-sig'),re.M)) for n,f in sources.items()}
pending=set(sources);done=set()
while pending:
    ready={n for n in pending if deps[n]<=done}
    assert ready,('cyclic dependencies',sorted(pending))
    pending-=ready;done|=ready
report={'module_count':len(sources),'module_targets':sorted(owners),'root_targets':sorted(root_targets),
        'root_extra_targets':sorted(set(root_targets)-set(owners)),
        'owners':dict(sorted(owners.items()))}
if a.mode=='freeze':
    assert len(sources)==365
    assert not a.manifest.exists(),'refuse to overwrite original inventory lock'
    a.manifest.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
else:
    original=json.loads(a.manifest.read_text())
    assert original['module_count']==365
    for k in ('module_targets','root_targets','root_extra_targets'):
        assert report[k]==original[k],('named inventory changed',k)
    print('Changed audit owners:',sum(report['owners'][t]!=original['owners'][t] for t in owners))
    print('Original modules:',original['module_count'],'actual compilation units:',len(sources))
print('PASS',a.mode,len(sources),'compilation units',len(owners),'module targets',len(root_targets),'root targets; no kernel certification')
