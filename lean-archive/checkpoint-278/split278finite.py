#!/usr/bin/env python3
"""Diagnostic lane only: separate each independent finite-gap sector.

Preserve every sector proof verbatim, including private definitions and
kernel arithmetic. Retain original q-level modules and theorem names.
Only audit ownership and import boundaries change. Never trust oleans
from another runner. Run after all ordinary source repairs.
"""
from pathlib import Path
import re,sys
from collections import Counter
w=Path(sys.argv[1]);d=w/'PathUAM';root=w/'PathUAM.lean';audit=w/'audit-targets.txt'
pat=r'^#print axioms (\S+)[ \t]*$'
imp=r'^import PathUAM\.(\w+)[ \t]*$'
r=root.read_text(encoding='utf-8-sig')
a=[tuple(l.split()) for l in audit.read_text(encoding='utf-8-sig').splitlines() if l.strip()]
names={p.stem for p in d.glob('*.lean')}
assert set(re.findall(imp,r,re.M))==names=={n for n,t in a}
assert len(a)==len({t for n,t in a})
origTargets=Counter(t for n,t in a)
rootTargets=re.findall(pat,r,re.M)
new={};owners={};aggregates={}
for i,expected in enumerate([4,8,8,6]):
    name=f'PathEvenFiniteGapCases{i}'
    p=d/(name+'.lean');s=p.read_text(encoding='utf-8-sig')
    blocks=list(re.finditer(r'^namespace (q\d+_b[01])\n[\s\S]*?^end \1[ \t]*\n',s,re.M))
    assert len(blocks)==expected,(name,len(blocks))
    header=s[:blocks[0].start()]
    ns='PathUAM.EvenFiniteInteger.Certificates'
    assert f'namespace {ns}\n' in header
    assert all(not s[x.end():y.start()].strip() for x,y in zip(blocks,blocks[1:]))
    tail=s[blocks[-1].end():]
    ts=re.findall(pat,s,re.M)
    assert len(ts)==expected*6+expected//2
    assert Counter(ts)==Counter(t for n,t in a if n==name)
    sectorNames=[]
    for m in blocks:
        sector=m[1];mod='PathEvenFiniteGap'+sector[0].upper()+sector[1:].replace('_b','B')
        st=[t for t in ts if t.startswith(ns+'.'+sector+'.')]
        assert len(st)==6 and mod not in names and mod not in new
        # Preserve exact block; only move the trailing namespace close and audit lines.
        new[mod]=header+m[0]+'\nend '+ns+'\n'+''.join('#print axioms '+t+'\n' for t in st)
        assert m[0] in new[mod]
        for t in st:
            assert t not in owners
            owners[t]=mod
        sectorNames.append(mod)
    remaining=[t for t in ts if t not in owners]
    assert len(remaining)==expected//2
    tail=re.sub(pat,lambda m:m[0] if m[1] in remaining else '',tail,flags=re.M)
    pos=list(re.finditer(imp,header,re.M))[-1].end()
    head=header[:pos]+''.join('\nimport PathUAM.'+n for n in sectorNames)+header[pos:]
    aggregates[name]=head+tail
    assert re.findall(pat,aggregates[name],re.M)==remaining
    print(name,'=>',len(sectorNames),'sector modules;',len(remaining),'unchanged q-level audit targets')
assert len(new)==26 and len(owners)==156
allSources={**new,**aggregates}
for n,s in allSources.items():
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',s,re.M),n
    assert set(re.findall(imp,s,re.M))<=names|new.keys(),n
    assert re.findall(pat,s,re.M)==[t for old,t in a if owners.get(t,old)==n],n
pos=list(re.finditer(imp,r,re.M))[-1].end()
r=r[:pos]+''.join('\nimport PathUAM.'+n for n in sorted(new))+r[pos:]
b=[(owners.get(t,n),t) for n,t in a]
assert Counter(t for n,t in b)==origTargets
assert re.findall(pat,r,re.M)==rootTargets
assert set(n for n,t in b)==names|new.keys()
for n,s in allSources.items():(d/(n+'.lean')).write_text(s)
root.write_text(r);audit.write_text(''.join(n+' '+t+'\n' for n,t in b))
print('CP278 diagnostic split:',len(names)+26,'compilation units;',len(b),'unchanged named targets;',len(rootTargets),'unchanged root targets')
