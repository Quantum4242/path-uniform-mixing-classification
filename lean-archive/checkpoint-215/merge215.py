#!/usr/bin/env python3
"""CP215: finite Fourier factorization and physical sector density.

CP213 merged verification passed: run 49011959165, job 150753118240,
257/257 selected modules, 7531 named targets, zero failures.
EnvelopeBridge 23/23, GlobalBudget 12/12, SectorInventory 13/13,
CanonicalSector 3/3, ActualSectorDensity 2/2. This is one coherent
source version, not a historical union. Artifact 16633631700.

Install CP214 first, then this overlay. CP215 adds one module and ten
named audit targets. Its analytic inputs are the already audited
EvenParity.relation_split, extend_freq, and Phase.haar_character.
Mathlib integral_finsetSum, integrable_finsetSum, integral_const_mul,
prod_subset and prod_mul_distrib signatures were checked against the
pinned revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
The candidate still needs Lean elaboration and axiom checking.
Next: certify the finite Fourier representation of the corrected
density and individual marked products, then construct physical full
phase law and finish the remaining manuscript modules.
"""
from pathlib import Path
import re
import sys

w=Path(sys.argv[1])
name='PathEvenSectorFourier'
src=(Path(__file__).resolve().parent/(name+'.lean')).read_text()
d=w/'PathUAM'
root=w/'PathUAM.lean'
audit=w/'audit-targets.txt'
r=root.read_text(encoding='utf-8-sig')
a=audit.read_text(encoding='utf-8-sig').splitlines()
pat=r'^#print axioms (\S+)[ \t]*$'
imports=list(re.finditer(r'^import PathUAM\.(\w+)[ \t]*$',r,re.M))
names={p.stem for p in d.glob('*.lean')}
assert len(names)==len(imports)==302
assert {m[1] for m in imports}==names
assert len(a)==7863 and len(re.findall(pat,r,re.M))==7890
assert {l.split()[0] for l in a}==names
assert name not in names
ts=re.findall(pat,src,re.M)
assert len(ts)==len(set(ts))==10
assert not set(ts)&set(re.findall(pat,r,re.M))
assert set(re.findall(r'^import PathUAM\.(\w+)[ \t]*$',src,re.M))<=names
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',src,re.M)
pos=imports[-1].end()
r=r[:pos]+'\nimport PathUAM.'+name+r[pos:]
r=r.rstrip()+'\n\n'+'\n'.join('#print axioms '+t for t in ts)+'\n'
a.extend(name+' '+t for t in ts)
assert len(re.findall(pat,r,re.M))==7900 and len(a)==7873
(d/(name+'.lean')).write_text(src)
root.write_text(r)
audit.write_text('\n'.join(a)+'\n')
assert len(list(d.glob('*.lean')))==303
print('PASS CP215 candidate inventory: 303 modules / 7873 module targets / 7900 aggregate targets; no new Lean certification')
