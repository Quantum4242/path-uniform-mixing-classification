#!/usr/bin/env python3
"""CP214 candidate installer, intentionally not attached to a live workflow.

Parent CP213 7a9434bda2cf4e625353aca33a77afe575e890a1.
Active merged audit 49011959165 was still running at this checkpoint.
Previous verified root run 49007911977: 163/165 modules, 6972 audited
targets in fully passed modules; EnvelopeBridge timed out, GlobalBudget
blocked. Sector run 49010990169: 134/136 modules, 778 targets in passed
modules; SectorInventory 12/13 partial, CanonicalSector blocked.
Local run 49002627651: 153/153 modules, 6806 targets, including 6473 local
rows. Cross-run module-name union (not a coherent source-hash certification):
252 modules / 7478 module target slots. Do not add counts from distinct runs.

CP214 adds one candidate module with five audit targets. Keep CP213 workflow
running. When scheduling the next consolidated batch, apply this installer
after CP213 assembly/repair and use PathEvenPhysicalSectorDensity as the
focused target. Inspect the exact effective EvenBudget.minN definition and
Lean errors before claiming the physical normalization lemma is audited.
The natural arithmetic was independently checked for m=0..20000 and both
selectors; this is not a proof or an audit. Main is unchanged.
"""
from pathlib import Path
import re
import sys

w=Path(sys.argv[1])
name='PathEvenPhysicalSectorDensity'
src=(Path(__file__).resolve().parent/(name+'.lean')).read_text()
d=w/'PathUAM'
root=w/'PathUAM.lean'
audit=w/'audit-targets.txt'
r=root.read_text(encoding='utf-8-sig')
a=audit.read_text(encoding='utf-8-sig').splitlines()
pat=r'^#print axioms (\S+)[ \t]*$'
imports=list(re.finditer(r'^import PathUAM\.(\w+)[ \t]*$',r,re.M))
names={p.stem for p in d.glob('*.lean')}
assert len(names)==len(imports)==301
assert {m[1] for m in imports}==names
assert len(a)==7858 and len(re.findall(pat,r,re.M))==7885
assert {l.split()[0] for l in a}==names
assert name not in names
ts=re.findall(pat,src,re.M)
assert len(ts)==len(set(ts))==5
assert not set(ts)&set(re.findall(pat,r,re.M))
assert set(re.findall(r'^import PathUAM\.(\w+)[ \t]*$',src,re.M))<=names
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',src,re.M)
pos=imports[-1].end()
r=r[:pos]+'\nimport PathUAM.'+name+r[pos:]
r=r.rstrip()+'\n\n'+'\n'.join('#print axioms '+t for t in ts)+'\n'
a.extend(name+' '+t for t in ts)
assert len(re.findall(pat,r,re.M))==7890 and len(a)==7863
(d/(name+'.lean')).write_text(src)
root.write_text(r)
audit.write_text('\n'.join(a)+'\n')
assert len(list(d.glob('*.lean')))==302
print('PASS CP214 candidate inventory: 302 modules / 7863 module targets / 7890 aggregate targets; no Lean certification')
