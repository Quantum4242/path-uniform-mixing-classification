#!/usr/bin/env python3
"""CP240 compatibility backport, not original PathUAM mathematics.
Upstream mathlib4 52aa05ef6593d24ba15f7b297b0d20ca83bafcc4.
Keep Lean and Mathlib pins unchanged. Verify imported proof on its own.
"""
from pathlib import Path
import re,sys
w=Path(sys.argv[1]);here=Path(__file__).resolve().parent
d=w/'PathUAM';root=w/'PathUAM.lean';audit=w/'audit-targets.txt'
r=root.read_text(encoding='utf-8-sig')
a=audit.read_text(encoding='utf-8-sig').splitlines()
pat=r'^#print axioms (\S+)[ \t]*$'
names={p.stem for p in d.glob('*.lean')}
assert len(names)==325 and len(a)==8391 and len(re.findall(pat,r,re.M))==8418
assert set(re.findall(r'^import PathUAM\.(\w+)[ \t]*$',r,re.M))==names
for part in ('AlgebraicPart','AnalyticalPart','Basic'):
    name='PathLindemann'+part
    src=(here/(name+'.lean')).read_text()
    ts=re.findall(pat,src,re.M)
    assert len(ts)==1 and name not in names
    assert not set(ts)&set(re.findall(pat,r,re.M))
    assert set(re.findall(r'^import PathUAM\.(\w+)[ \t]*$',src,re.M))<=names
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',src,re.M)
    pos=list(re.finditer(r'^import PathUAM\.\w+[ \t]*$',r,re.M))[-1].end()
    r=r[:pos]+'\nimport PathUAM.'+name+r[pos:]
    r=r.rstrip()+'\n\n'+'\n'.join('#print axioms '+t for t in ts)+'\n'
    a.extend(name+' '+t for t in ts)
    (d/(name+'.lean')).write_text(src)
    names.add(name)
assert len(names)==328 and len(a)==8394 and len(re.findall(pat,r,re.M))==8421
root.write_text(r);audit.write_text('\n'.join(a)+'\n')
print('PASS CP240: 328 modules / 8394 module targets / 8421 aggregate targets; imported proofs are candidates until audit')
