#!/usr/bin/env python3
"""CP223 finite relation certificate data and general candidate bridge.
Install after merge221.py and repair222.py.

Independent exact generation: all 26 sectors, 1032 nonzero vectors,
all 402 pivots have denominator 1; coefficient range [-2,2].
103288 search nodes, 1058 surviving leaves including 26 zero vectors.
The original free ball had 30094218 leaves. 402 sparse row witnesses
with 1827 total nonzero entries, scales 1 or 2, checked exactly.

These data are not kernel certificates yet. The new generic source
proves the algebraic form of the row reconstruction and safe pruning.
Remaining: prove primitive-root power independence and reduction of
each energy column, certify concrete row witness equalities, connect
the pruned enumeration to a complete relation list, then verify gaps.
CP222 run 49071325568 is active; this new module is not in that run.
"""
from pathlib import Path
import re,sys
w=Path(sys.argv[1]); here=Path(__file__).resolve().parent
d=w/'PathUAM'; root=w/'PathUAM.lean'; audit=w/'audit-targets.txt'
name='PathEvenFinitePrune'
src=(here/(name+'.lean')).read_text()
r=root.read_text(encoding='utf-8-sig')
a=audit.read_text(encoding='utf-8-sig').splitlines()
pat=r'^#print axioms (\S+)[ \t]*$'
imps=list(re.finditer(r'^import PathUAM\.(\w+)[ \t]*$',r,re.M))
names={p.stem for p in d.glob('*.lean')}
assert len(names)==len(imps)==309
assert {m[1] for m in imps}==names
assert len(a)==7952 and len(re.findall(pat,r,re.M))==7979
assert {l.split()[0] for l in a}==names
ts=re.findall(pat,src,re.M)
assert len(ts)==len(set(ts))==7 and name not in names
assert not set(ts)&set(re.findall(pat,r,re.M))
assert set(re.findall(r'^import PathUAM\.(\w+)[ \t]*$',src,re.M))<=names
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',src,re.M)
pos=imps[-1].end()
r=r[:pos]+'\nimport PathUAM.'+name+r[pos:]
r=r.rstrip()+'\n\n'+'\n'.join('#print axioms '+t for t in ts)+'\n'
a.extend(name+' '+t for t in ts)
assert len(a)==7959 and len(re.findall(pat,r,re.M))==7986
(d/(name+'.lean')).write_text(src)
root.write_text(r);audit.write_text('\n'.join(a)+'\n')
assert len(list(d.glob('*.lean')))==310
print('PASS CP223 inventory: 310 modules / 7959 module targets / 7986 aggregate targets; no new Lean certification')
