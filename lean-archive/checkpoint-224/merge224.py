#!/usr/bin/env python3
"""CP224 after CP223. First concrete finite relation pilot: q20/q28.
3 generic power-basis targets + 36 concrete cyclotomic, row, column,
frequency, reconstruction and complete-list targets. All candidates.
The remaining 22 sectors require the generated general pruned search
proof and the concrete coefficient budget audit. No claim of UAM for
the two pilot moduli until the gap and original readout are certified.
"""
from pathlib import Path
import re,sys
w=Path(sys.argv[1]); here=Path(__file__).resolve().parent
d=w/'PathUAM'; root=w/'PathUAM.lean'; audit=w/'audit-targets.txt'
r=root.read_text(encoding='utf-8-sig')
a=audit.read_text(encoding='utf-8-sig').splitlines()
pat=r'^#print axioms (\S+)[ \t]*$'
names={p.stem for p in d.glob('*.lean')}
imps=list(re.finditer(r'^import PathUAM\.(\w+)[ \t]*$',r,re.M))
assert len(names)==len(imps)==310
assert {m[1] for m in imps}==names
assert len(a)==7959 and len(re.findall(pat,r,re.M))==7986
assert {l.split()[0] for l in a}==names
new=[]
for name,count in [('PathEvenFiniteKernel',3),('PathEvenFinitePilot',36)]:
    src=(here/(name+'.lean')).read_text()
    ts=re.findall(pat,src,re.M)
    assert name not in names and len(ts)==len(set(ts))==count
    assert not set(ts)&set(re.findall(pat,r,re.M))
    assert set(re.findall(r'^import PathUAM\.(\w+)[ \t]*$',src,re.M))<=names
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',src,re.M)
    imps=list(re.finditer(r'^import PathUAM\.(\w+)[ \t]*$',r,re.M))
    pos=imps[-1].end()
    r=r[:pos]+'\nimport PathUAM.'+name+r[pos:]
    r=r.rstrip()+'\n\n'+'\n'.join('#print axioms '+t for t in ts)+'\n'
    a.extend(name+' '+t for t in ts)
    names.add(name);new.append((name,src))
assert len(names)==312 and len(a)==7998 and len(re.findall(pat,r,re.M))==8025
for name,src in new:(d/(name+'.lean')).write_text(src)
root.write_text(r);audit.write_text('\n'.join(a)+'\n')
assert len(list(d.glob('*.lean')))==312
print('PASS CP224 inventory: 312 modules / 7998 module targets / 8025 aggregate targets; no new Lean certification')
