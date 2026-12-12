#!/usr/bin/env python3
"""CP216 candidate overlay, after CP214 and CP215.

The CP215 full audit run 49013412871 passed source installation and was
still compiling when CP216 was created. No duplicate compile launched.
CP213 remains the coherent certified baseline: 257 modules / 7531
module targets in run 49011959165.

CP216 supplies a finite Fourier representation predicate with closure
under addition, scalar multiplication, multiplication, sums and cosine;
actual sector restriction and integral factorization; and the exact
manuscript trial polynomial and correction-formula representation.
Still required: identify paperTrial with the actual EvenFourier.trial,
unfold Correction.density to the correction formula, and apply these
lemmas to the physical positive-mode moments. The compressed original
trial source was not directly accessible via the GitHub file API.
Request effective PathEvenFourier / PathEvenCorrection source in the
next consolidated validation batch if necessary. Candidate only.
"""
from pathlib import Path
import re,sys
w=Path(sys.argv[1])
name='PathEvenFourierAlgebra'
src=(Path(__file__).resolve().parent/(name+'.lean')).read_text()
d=w/'PathUAM'
root=w/'PathUAM.lean'
audit=w/'audit-targets.txt'
r=root.read_text(encoding='utf-8-sig')
a=audit.read_text(encoding='utf-8-sig').splitlines()
pat=r'^#print axioms (\S+)[ \t]*$'
imports=list(re.finditer(r'^import PathUAM\.(\w+)[ \t]*$',r,re.M))
names={p.stem for p in d.glob('*.lean')}
assert len(names)==len(imports)==303
assert {m[1] for m in imports}==names
assert len(a)==7873 and len(re.findall(pat,r,re.M))==7900
assert {l.split()[0] for l in a}==names
assert name not in names
ts=re.findall(pat,src,re.M)
assert len(ts)==len(set(ts))==14
assert not set(ts)&set(re.findall(pat,r,re.M))
assert set(re.findall(r'^import PathUAM\.(\w+)[ \t]*$',src,re.M))<=names
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',src,re.M)
pos=imports[-1].end()
r=r[:pos]+'\nimport PathUAM.'+name+r[pos:]
r=r.rstrip()+'\n\n'+'\n'.join('#print axioms '+t for t in ts)+'\n'
a.extend(name+' '+t for t in ts)
assert len(re.findall(pat,r,re.M))==7914 and len(a)==7887
(d/(name+'.lean')).write_text(src)
root.write_text(r)
audit.write_text('\n'.join(a)+'\n')
assert len(list(d.glob('*.lean')))==304
print('PASS CP216 candidate inventory: 304 modules / 7887 module targets / 7914 aggregate targets; no new Lean certification')
