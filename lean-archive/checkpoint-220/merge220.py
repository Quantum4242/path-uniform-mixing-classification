#!/usr/bin/env python3
"""CP220: after CP218 repairs and CP219 overlay, replace the not-yet
submitted PhysicalTarget candidate with the shared SectorSpec proof.
Preserve every CP219 audit name, add six shared-interface targets and
four finite relation-list bridge targets. No repeat of the spectral
proof for small moduli. This is candidate source only.

CP218 run 49069977726: source assembly/repair steps passed, kernel audit
still running at archive time. Last completed CP215: 288/303, 7774
certified targets. Do not count the finite exception bounds as Lean
certified: each complete radius-ten list and finiteGap still needs
a kernel proof. CP218 active run was not interrupted.
"""
from pathlib import Path
import sys,re
w=Path(sys.argv[1]); here=Path(__file__).resolve().parent
d=w/'PathUAM'; root=w/'PathUAM.lean'; audit=w/'audit-targets.txt'
r=root.read_text(encoding='utf-8-sig')
a=audit.read_text(encoding='utf-8-sig').splitlines()
pat=r'^#print axioms (\S+)[ \t]*$'
imps=list(re.finditer(r'^import PathUAM\.(\w+)[ \t]*$',r,re.M))
names={p.stem for p in d.glob('*.lean')}
assert len(names)==len(imps)==307
assert {m[1] for m in imps}==names
assert len(a)==7939 and len(re.findall(pat,r,re.M))==7966
assert {l.split()[0] for l in a}==names
name='PathEvenPhysicalTarget'
old=(d/(name+'.lean')).read_text()
src=(here/(name+'.lean')).read_text()
oldts=re.findall(pat,old,re.M); ts=re.findall(pat,src,re.M)
assert len(oldts)==24 and len(ts)==len(set(ts))==30
assert set(oldts)<set(ts)
added=[t for t in ts if t not in oldts]
assert len(added)==6 and not set(added)&set(re.findall(pat,r,re.M))
assert set(re.findall(r'^import PathUAM\.(\w+)[ \t]*$',src,re.M))<=names
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',src,re.M)
r=r.rstrip()+'\n\n'+'\n'.join('#print axioms '+t for t in added)+'\n'
a.extend(name+' '+t for t in added)
newname='PathEvenFiniteGap'
newsrc=(here/(newname+'.lean')).read_text()
newts=re.findall(pat,newsrc,re.M)
assert newname not in names and len(newts)==len(set(newts))==4
assert not set(newts)&set(re.findall(pat,r,re.M))
assert set(re.findall(r'^import PathUAM\.(\w+)[ \t]*$',newsrc,re.M))<=names
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',newsrc,re.M)
pos=imps[-1].end()
r=r[:pos]+'\nimport PathUAM.'+newname+r[pos:]
r=r.rstrip()+'\n\n'+'\n'.join('#print axioms '+t for t in newts)+'\n'
a.extend(newname+' '+t for t in newts)
assert len(a)==7949 and len(re.findall(pat,r,re.M))==7976
(d/(name+'.lean')).write_text(src)
(d/(newname+'.lean')).write_text(newsrc)
root.write_text(r); audit.write_text('\n'.join(a)+'\n')
assert len(list(d.glob('*.lean')))==308
print('PASS CP220 inventory 308 modules / 7949 module targets / 7976 aggregate targets; no new Lean certification')
