#!/usr/bin/env python3
"""CP227 after merge226. Add the reconstruction bridge and deterministic
certificate source for every remaining finite sector. Generated sources
are candidates until a coherent kernel audit passes.

CP225 run 49072945634 is active, its source assembly and repairs passed.
Independent checks of all 26 sectors: 504 polynomial division identities,
7936 free-basis matrix identities; all passed exactly. The generator
also rechecks all row witnesses and permutation maps before writing.
No new audit target is claimed certified.
"""
from pathlib import Path
import re,sys
from generate227 import generate
w=Path(sys.argv[1]); here=Path(__file__).resolve().parent
d=w/'PathUAM'; root=w/'PathUAM.lean'; audit=w/'audit-targets.txt'
r=root.read_text(encoding='utf-8-sig')
a=audit.read_text(encoding='utf-8-sig').splitlines()
pat=r'^#print axioms (\S+)[ \t]*$'
imps=list(re.finditer(r'^import PathUAM\.(\w+)[ \t]*$',r,re.M))
names={p.stem for p in d.glob('*.lean')}
assert len(names)==len(imps)==313
assert {m[1] for m in imps}==names
assert len(a)==8006 and len(re.findall(pat,r,re.M))==8033
assert {l.split()[0] for l in a}==names
# Generalize the accumulated pivot vector as well as the budget when
# inducting on the number of free coordinates.
p=d/'PathEvenFiniteSearch.lean';old=p.read_text()
assert old.count('induction d generalizing B with')==2
new=old.replace('induction d generalizing B with','induction d generalizing P B with')
assert re.findall(pat,old,re.M)==re.findall(pat,new,re.M)
mods=[('PathEvenFiniteReconstruction',(here/'PathEvenFiniteReconstruction.lean').read_text())]+generate()
expected=[7,29,56,56,42]
assert len(mods)==5
for (name,src),count in zip(mods,expected):
    ts=re.findall(pat,src,re.M)
    assert name not in names and len(ts)==len(set(ts))==count,(name,len(ts),count)
    assert not set(ts)&set(re.findall(pat,r,re.M))
    assert set(re.findall(r'^import PathUAM\.(\w+)[ \t]*$',src,re.M))<=names
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',src,re.M)
    imps=list(re.finditer(r'^import PathUAM\.(\w+)[ \t]*$',r,re.M))
    pos=imps[-1].end()
    r=r[:pos]+'\nimport PathUAM.'+name+r[pos:]
    r=r.rstrip()+'\n\n'+'\n'.join('#print axioms '+t for t in ts)+'\n'
    a.extend(name+' '+t for t in ts)
    names.add(name)
assert len(names)==318 and len(a)==8196 and len(re.findall(pat,r,re.M))==8223
p.write_text(new)
for name,src in mods:(d/(name+'.lean')).write_text(src)
root.write_text(r);audit.write_text('\n'.join(a)+'\n')
assert len(list(d.glob('*.lean')))==318
print('PASS CP227 generated inventory: 318 modules / 8196 module targets / 8223 aggregate targets; no new Lean certification')
