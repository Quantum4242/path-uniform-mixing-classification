#!/usr/bin/env python3
"""CP217 overlay after CP214, CP215, CP216. Candidate only.

CP215 full run 49013412871 still compiling at archive time; its source
installation and exact arithmetic workflow passed. CP213 is the last
coherent completed certificate: 257 modules, 7531 module audit targets.

Source recovery this round: decoded CP109 ZIP (EvenBudget, EvenSpectrum),
and all five CP131 xz chunks (EvenFourier, EvenCorrection, EvenMarks,
EvenReadout). Reused the exact trial_eq, mode, expectation, correction
and uniform_of_density interfaces, not a substitute polynomial.
No source was fetched from a mutable external library. Mathlib inversion
and integral interfaces were checked at pinned revision.

CP217 adds WeightedMoments (12 targets) and PhysicalProduct (16 targets).
The product density has candidate proofs of mass one, positivity,
finite Fourier representation of each actual sector, inversion symmetry
and weighted character/cosine factorization. Cross-sector sum vanishes.
Still need signed difference, all within-sector moments, index transport,
physicalTarget matching, and final readout; do not claim uniform mixing.

The CP214 minN formula has now been read directly: 4*n+2*bias b-1.
Include its bias unfolding in the next consolidated repair if necessary.
Do not alter an active verification branch or count candidate targets as
certified until the next audit has completed.
"""
from pathlib import Path
import re,sys
w=Path(sys.argv[1])
d=w/'PathUAM'
root=w/'PathUAM.lean'
audit=w/'audit-targets.txt'
r=root.read_text(encoding='utf-8-sig')
a=audit.read_text(encoding='utf-8-sig').splitlines()
pat=r'^#print axioms (\S+)[ \t]*$'
imports=list(re.finditer(r'^import PathUAM\.(\w+)[ \t]*$',r,re.M))
names={p.stem for p in d.glob('*.lean')}
assert len(names)==len(imports)==304
assert {m[1] for m in imports}==names
assert len(a)==7887 and len(re.findall(pat,r,re.M))==7914
assert {l.split()[0] for l in a}==names
new=[]
for name,expected in [('PathEvenWeightedMoments',12),('PathEvenPhysicalProduct',16)]:
    src=(Path(__file__).resolve().parent/(name+'.lean')).read_text()
    assert name not in names
    ts=re.findall(pat,src,re.M)
    assert len(ts)==len(set(ts))==expected
    assert not set(ts)&set(re.findall(pat,r,re.M))
    assert set(re.findall(r'^import PathUAM\.(\w+)[ \t]*$',src,re.M))<=names
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',src,re.M)
    imports=list(re.finditer(r'^import PathUAM\.(\w+)[ \t]*$',r,re.M))
    pos=imports[-1].end()
    r=r[:pos]+'\nimport PathUAM.'+name+r[pos:]
    r=r.rstrip()+'\n\n'+'\n'.join('#print axioms '+t for t in ts)+'\n'
    a.extend(name+' '+t for t in ts)
    names.add(name)
    new.append((name,src))
assert len(names)==306 and len(a)==7915 and len(re.findall(pat,r,re.M))==7942
for name,src in new:
    (d/(name+'.lean')).write_text(src)
root.write_text(r)
audit.write_text('\n'.join(a)+'\n')
assert len(list(d.glob('*.lean')))==306
print('PASS CP217 candidate inventory: 306 modules / 7915 module targets / 7942 aggregate targets; no new Lean certification')
