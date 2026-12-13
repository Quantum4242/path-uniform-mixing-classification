#!/usr/bin/env python3
"""CP219 after CP218 repairs. Candidate large-even sufficiency theorem.

CP215 all-module result: 288/303 modules, 7774 certified module targets.
Six direct failures, nine blocked; CP218 focused run 49069977726 repairs
minN, SectorFourier rewrites and PatternOrbit, and compiles CP216/217.
CP219 is not included in that active run.

Recovered actual EvenReadout.uniform_of_density and EvenSpectrum
targets. New PhysicalTarget transports every mark, including repeated
positive modes, reversed signed differences, and both cross-sector
orientations. The candidate uniform_large_even statement has no
density assumptions. It needs fresh Lean certification.
Fix the namespace of the actual corrected density in the preceding
PhysicalProduct module if the active compiler confirms this issue.
The minN, sector indexing and actual target definitions are unchanged.
Remaining old failures require source-based repairs; Q35Mixing timed
out, not an established mathematical counterexample. Do not count
failed declaration elaboration artifacts as kernel proofs.
"""
from pathlib import Path
import sys,re
w=Path(sys.argv[1])
d=w/'PathUAM'
root=w/'PathUAM.lean'
audit=w/'audit-targets.txt'
name='PathEvenPhysicalTarget'
src=(Path(__file__).resolve().parent/(name+'.lean')).read_text()
r=root.read_text(encoding='utf-8-sig')
a=audit.read_text(encoding='utf-8-sig').splitlines()
pat=r'^#print axioms (\S+)[ \t]*$'
imports=list(re.finditer(r'^import PathUAM\.(\w+)[ \t]*$',r,re.M))
names={p.stem for p in d.glob('*.lean')}
assert len(names)==len(imports)==306
assert {m[1] for m in imports}==names
assert len(a)==7915 and len(re.findall(pat,r,re.M))==7942
assert {l.split()[0] for l in a}==names
assert name not in names
ts=re.findall(pat,src,re.M)
assert len(ts)==len(set(ts))==24
assert not set(ts)&set(re.findall(pat,r,re.M))
assert set(re.findall(r'^import PathUAM\.(\w+)[ \t]*$',src,re.M))<=names
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',src,re.M)
pos=imports[-1].end()
r=r[:pos]+'\nimport PathUAM.'+name+r[pos:]
r=r.rstrip()+'\n\n'+'\n'.join('#print axioms '+t for t in ts)+'\n'
a.extend(name+' '+t for t in ts)
assert len(a)==7939 and len(re.findall(pat,r,re.M))==7966
(d/(name+'.lean')).write_text(src)
root.write_text(r)
audit.write_text('\n'.join(a)+'\n')
assert len(list(d.glob('*.lean')))==307
print('PASS CP219 candidate inventory: 307 modules / 7939 module targets / 7966 aggregate targets; no new Lean certification')
