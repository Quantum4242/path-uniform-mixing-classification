#!/usr/bin/env python3
"""CP259 add small odd grid cases after CP257."""
from pathlib import Path
import re,sys
w=Path(sys.argv[1]);d=w/'PathUAM';root=w/'PathUAM.lean';audit=w/'audit-targets.txt'
name='PathGridSmallOdd';s=(Path(__file__).resolve().parent/(name+'.lean')).read_text()
r=root.read_text(encoding='utf-8-sig');a=audit.read_text(encoding='utf-8-sig').splitlines()
pat=r'^#print axioms (\S+)[ \t]*$'
names={p.stem for p in d.glob('*.lean')}
assert len(names)==344 and len(a)==8458 and len(re.findall(pat,r,re.M))==8485
assert name not in names
ts=re.findall(pat,s,re.M)
assert len(ts)==len(set(ts))==2 and not set(ts)&set(re.findall(pat,r,re.M))
assert set(re.findall(r'^import PathUAM\.(\w+)[ \t]*$',s,re.M))<=names
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',s,re.M)
pos=list(re.finditer(r'^import PathUAM\.\w+[ \t]*$',r,re.M))[-1].end()
r=r[:pos]+'\nimport PathUAM.'+name+r[pos:]
r=r.rstrip()+'\n\n'+'\n'.join('#print axioms '+t for t in ts)+'\n'
a.extend(name+' '+t for t in ts)
assert len(a)==8460 and len(re.findall(pat,r,re.M))==8487
(d/(name+'.lean')).write_text(s);root.write_text(r);audit.write_text('\n'.join(a)+'\n')
print('CP259: 345 modules / 8460 targets / 8487 aggregate targets')
