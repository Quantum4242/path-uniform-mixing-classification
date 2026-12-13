#!/usr/bin/env python3
"""CP257: preserve all finite certificates; add only the grid conclusions."""
from pathlib import Path
import re,sys
w=Path(sys.argv[1]);d=w/'PathUAM';root=w/'PathUAM.lean';audit=w/'audit-targets.txt'
r=root.read_text(encoding='utf-8-sig');a=audit.read_text(encoding='utf-8-sig').splitlines()
pat=r'^#print axioms (\S+)[ \t]*$'
names={p.stem for p in d.glob('*.lean')}
assert len(names)==338 and len(a)==8442 and len(re.findall(pat,r,re.M))==8469
for name,count in [["PathGridFiniteEven",1],["PathGridFiniteEvenCases0",2],["PathGridFiniteEvenCases1",4],["PathGridFiniteEvenCases2",4],["PathGridFiniteEvenCases3",3],["PathGridFiniteEvenDispatch",2]]:
    s=(Path(__file__).resolve().parent/(name+'.lean')).read_text()
    assert name not in names
    ts=re.findall(pat,s,re.M)
    assert len(ts)==len(set(ts))==count and not set(ts)&set(re.findall(pat,r,re.M))
    assert set(re.findall(r'^import PathUAM\.(\w+)[ \t]*$',s,re.M))<=names
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',s,re.M)
    pos=list(re.finditer(r'^import PathUAM\.\w+[ \t]*$',r,re.M))[-1].end()
    r=r[:pos]+'\nimport PathUAM.'+name+r[pos:]
    r=r.rstrip()+'\n\n'+'\n'.join('#print axioms '+t for t in ts)+'\n'
    a.extend(name+' '+t for t in ts)
    names.add(name);(d/(name+'.lean')).write_text(s)
assert len(names)==344 and len(a)==8458 and len(re.findall(pat,r,re.M))==8485
root.write_text(r);audit.write_text('\n'.join(a)+'\n')
print('CP257: 344 modules / 8458 targets / 8485 aggregate targets')
