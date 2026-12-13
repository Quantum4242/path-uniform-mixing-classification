#!/usr/bin/env python3
"""CP226 after CP225 repair. Executable free-coordinate search and
both directions of its total-weight specification. All 8 new targets
are candidates, not yet included in the CP225 running audit.

CP222: 288/301, 7802 module targets. FourierAlgebra, SelectedTransport,
TripleTargetCounts passed. Union of successful CP215/218/222 modules
is 294 modules / 7824 targets, subject to coherent full final audit.
CP224: 136/139; 5 parsed finite-prune declarations axiom-clean, module
failed on reserved identifier partial. These 5 are not included in
the cumulative complete-module count.
CP225 running: 49072945634. It applies three guarded repairs and emits
effective source of SymTransport, TripleQ39, 385Closure, EvenCorrection,
EvenMomentIdentification and EvenSignedCost. Inspect exact source and
compiler errors before modifying remaining legacy modules.
"""
from pathlib import Path
import re,sys
w=Path(sys.argv[1]); here=Path(__file__).resolve().parent
d=w/'PathUAM'; root=w/'PathUAM.lean'; audit=w/'audit-targets.txt'
name='PathEvenFiniteSearch'
src=(here/(name+'.lean')).read_text()
r=root.read_text(encoding='utf-8-sig')
a=audit.read_text(encoding='utf-8-sig').splitlines()
pat=r'^#print axioms (\S+)[ \t]*$'
imps=list(re.finditer(r'^import PathUAM\.(\w+)[ \t]*$',r,re.M))
names={p.stem for p in d.glob('*.lean')}
assert len(names)==len(imps)==312
assert {m[1] for m in imps}==names
assert len(a)==7998 and len(re.findall(pat,r,re.M))==8025
assert {l.split()[0] for l in a}==names
ts=re.findall(pat,src,re.M)
assert len(ts)==len(set(ts))==8 and name not in names
assert not set(ts)&set(re.findall(pat,r,re.M))
assert set(re.findall(r'^import PathUAM\.(\w+)[ \t]*$',src,re.M))<=names
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',src,re.M)
pos=imps[-1].end()
r=r[:pos]+'\nimport PathUAM.'+name+r[pos:]
r=r.rstrip()+'\n\n'+'\n'.join('#print axioms '+t for t in ts)+'\n'
a.extend(name+' '+t for t in ts)
assert len(a)==8006 and len(re.findall(pat,r,re.M))==8033
(d/(name+'.lean')).write_text(src)
root.write_text(r);audit.write_text('\n'.join(a)+'\n')
assert len(list(d.glob('*.lean')))==313
print('PASS CP226 inventory: 313 modules / 8006 module targets / 8033 aggregate targets; no new Lean certification')
