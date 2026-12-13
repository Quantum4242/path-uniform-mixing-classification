#!/usr/bin/env python3
"""Install CP221 after merge220.py. Candidate source only.
Independent BigInt recurrence against original small-density.log gave
23/26 positive pattern cost margins. The remaining sectors are
(q,b)=(20,0),(50,1),(70,1), with original exact signed-gap route retained.
All counts in the log require a Lean completeness proof. The three
new declarations reduce the other sectors to exact count and cost
certificates; no small-sector uniformity theorem is yet certified.
CP218 run 49069977726 was still running; no duplicate CI launched.
"""
from pathlib import Path
import re,sys
w=Path(sys.argv[1]); here=Path(__file__).resolve().parent
d=w/'PathUAM'; root=w/'PathUAM.lean'; audit=w/'audit-targets.txt'
name='PathEvenSmallBudget'
src=(here/(name+'.lean')).read_text()
r=root.read_text(encoding='utf-8-sig')
a=audit.read_text(encoding='utf-8-sig').splitlines()
pat=r'^#print axioms (\S+)[ \t]*$'
imps=list(re.finditer(r'^import PathUAM\.(\w+)[ \t]*$',r,re.M))
names={p.stem for p in d.glob('*.lean')}
assert len(names)==len(imps)==308
assert {m[1] for m in imps}==names
assert len(a)==7949 and len(re.findall(pat,r,re.M))==7976
assert {l.split()[0] for l in a}==names
ts=re.findall(pat,src,re.M)
assert len(ts)==len(set(ts))==3 and name not in names
assert not set(ts)&set(re.findall(pat,r,re.M))
assert set(re.findall(r'^import PathUAM\.(\w+)[ \t]*$',src,re.M))<=names
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',src,re.M)
pos=imps[-1].end()
r=r[:pos]+'\nimport PathUAM.'+name+r[pos:]
r=r.rstrip()+'\n\n'+'\n'.join('#print axioms '+t for t in ts)+'\n'
a.extend(name+' '+t for t in ts)
assert len(a)==7952 and len(re.findall(pat,r,re.M))==7979
(d/(name+'.lean')).write_text(src)
root.write_text(r);audit.write_text('\n'.join(a)+'\n')
assert len(list(d.glob('*.lean')))==309
print('PASS CP221 inventory 309 modules / 7952 module targets / 7979 aggregate targets; no new Lean certification')
