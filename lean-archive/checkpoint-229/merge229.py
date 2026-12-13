#!/usr/bin/env python3
"""CP229 after CP228. Exact integer Fourier recurrence and positivity bridge.
26/26 exact signed gaps positive in independently executed BigInt arithmetic.
All 9 new Lean targets are candidates. No new kernel certification claimed.
The arithmetic certificate must still be connected to each complete R, and
the large relation sums should use compact checked coefficient lookup/DAG
rather than repeated naive evaluation if the kernel is too slow.
"""
from pathlib import Path
import re,sys
w=Path(sys.argv[1]); here=Path(__file__).resolve().parent
d=w/'PathUAM'; root=w/'PathUAM.lean'; audit=w/'audit-targets.txt'
name='PathEvenFiniteInteger'
src=(here/(name+'.lean')).read_text()
r=root.read_text(encoding='utf-8-sig')
a=audit.read_text(encoding='utf-8-sig').splitlines()
pat=r'^#print axioms (\S+)[ \t]*$'
imps=list(re.finditer(r'^import PathUAM\.(\w+)[ \t]*$',r,re.M))
names={p.stem for p in d.glob('*.lean')}
assert len(names)==len(imps)==318
assert {m[1] for m in imps}==names
assert len(a)==8196 and len(re.findall(pat,r,re.M))==8223
assert {l.split()[0] for l in a}==names
ts=re.findall(pat,src,re.M)
assert len(ts)==len(set(ts))==9 and name not in names
assert not set(ts)&set(re.findall(pat,r,re.M))
assert set(re.findall(r'^import PathUAM\.(\w+)[ \t]*$',src,re.M))<=names
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',src,re.M)
pos=imps[-1].end()
r=r[:pos]+'\nimport PathUAM.'+name+r[pos:]
r=r.rstrip()+'\n\n'+'\n'.join('#print axioms '+t for t in ts)+'\n'
a.extend(name+' '+t for t in ts)
assert len(a)==8205 and len(re.findall(pat,r,re.M))==8232
(d/(name+'.lean')).write_text(src)
root.write_text(r);audit.write_text('\n'.join(a)+'\n')
assert len(list(d.glob('*.lean')))==319
print('PASS CP229 inventory: 319 modules / 8205 module targets / 8232 aggregate targets; no new Lean certification')
