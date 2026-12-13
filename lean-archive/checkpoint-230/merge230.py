#!/usr/bin/env python3
"""CP230 after CP229: checked coefficient lookup and concrete final
finite-sector readout certificates. 12 generic + 156 sector-specific
+ 13 final finite UAM targets. Generated proofs are candidates.
CP229 run 49075419622 passed source assembly and signed-gap exact
arithmetic; its Lean audit was running at archive creation.
"""
from pathlib import Path
import re,sys
from generate230 import generate
w=Path(sys.argv[1]);here=Path(__file__).resolve().parent
d=w/'PathUAM';root=w/'PathUAM.lean';audit=w/'audit-targets.txt'
r=root.read_text(encoding='utf-8-sig')
a=audit.read_text(encoding='utf-8-sig').splitlines()
pat=r'^#print axioms (\S+)[ \t]*$'
imps=list(re.finditer(r'^import PathUAM\.(\w+)[ \t]*$',r,re.M))
names={p.stem for p in d.glob('*.lean')}
assert len(names)==len(imps)==319
assert {m[1] for m in imps}==names
assert len(a)==8205 and len(re.findall(pat,r,re.M))==8232
assert {l.split()[0] for l in a}==names
mods=[('PathEvenFiniteLookup',(here/'PathEvenFiniteLookup.lean').read_text())]+generate()
expected=[12,26,52,52,39]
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
assert len(names)==324 and len(a)==8386 and len(re.findall(pat,r,re.M))==8413
for name,src in mods:(d/(name+'.lean')).write_text(src)
root.write_text(r);audit.write_text('\n'.join(a)+'\n')
assert len(list(d.glob('*.lean')))==324
print('PASS CP230 planned inventory: 324 modules / 8386 module targets / 8413 aggregate targets; no new Lean certification')
