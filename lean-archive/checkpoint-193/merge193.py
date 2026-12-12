#!/usr/bin/env python3
from pathlib import Path
import re,sys,hashlib
w=Path(sys.argv[1]);here=Path(__file__).resolve().parent
name='PathEvenCentral35CompanionActual';s=(here/(name+'.lean')).read_text()
rpath=w/'PathUAM.lean';apath=w/'audit-targets.txt'
r=rpath.read_text();a=apath.read_text().splitlines()
rx=r'^#print axioms (\S+)[ \t]*$';ts=re.findall(rx,s,re.M)
imps=list(re.finditer(r'^import PathUAM\.(\w+)[ \t]*$',r,re.M))
assert len(imps)==187 and len(a)==1320 and len(re.findall(rx,r,re.M))==1347
assert len(ts)==len(set(ts))==5 and not set(ts)&set(re.findall(rx,r,re.M))
assert set(re.findall(r'^import PathUAM\.(\w+)',s,re.M))<={m[1] for m in imps}
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',s,re.M)
dst=w/'PathUAM'/(name+'.lean');assert not dst.exists()
pos=imps[-1].end();r=r[:pos]+'\nimport PathUAM.'+name+r[pos:]
r=r.rstrip()+'\n\n'+'\n'.join('#print axioms '+t for t in ts)+'\n'
a += [name+' '+t for t in ts]
assert len(re.findall(rx,r,re.M))==1352 and len(a)==1325
dst.write_text(s);rpath.write_text(r);apath.write_text('\n'.join(a)+'\n')
assert len(list((w/'PathUAM').glob('*.lean')))==188
print('PASS 188 modules / 1325 module targets / 1352 aggregate targets')
