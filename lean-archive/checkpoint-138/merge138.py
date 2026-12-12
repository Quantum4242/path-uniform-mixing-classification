#!/usr/bin/env python3
"""Install checkpoint138 after assembly of checkpoint137."""
from pathlib import Path
import sys,re,hashlib
w=Path(sys.argv[1]);here=Path(__file__).resolve().parent
name="PathEvenHistogramRead"
source=(here/(name+".lean")).read_bytes()
assert hashlib.sha256(source).hexdigest()=="10f80f6d56ed23eab5bf278e62dd69881bd96d86f0d1680f077300a3ffea78fb"
dst=w/"PathUAM"/(name+".lean")
root=w/"PathUAM.lean";audit=w/"audit-targets.txt"
assert not dst.exists()
r=root.read_text();a=audit.read_text().splitlines();s=source.decode("utf-8")
rx=r"^#print axioms (\S+)[ \t]*$"
ts=re.findall(rx,s,re.M);rt=re.findall(rx,r,re.M)
imps=list(re.finditer(r"^import PathUAM\.(\w+)[ \t]*$",r,re.M))
assert len(imps)==134 and len(a)==923 and len(rt)==950
assert len(ts)==len(set(ts))==7 and not set(ts)&set(rt)
assert set(re.findall(r"^import PathUAM\.(\w+)",s,re.M))<={m[1] for m in imps}
assert not re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*axiom\s",s,re.M)
pos=imps[-1].end();r=r[:pos]+"\nimport PathUAM."+name+r[pos:]
r=r.rstrip()+"\n\n"+"\n".join("#print axioms "+t for t in ts)+"\n"
a += [name+" "+t for t in ts]
assert len(re.findall(rx,r,re.M))==957 and len(a)==930
dst.write_bytes(source);root.write_text(r);audit.write_text("\n".join(a)+"\n")
assert len(list((w/"PathUAM").glob("*.lean")))==135
print("PASS checkpoint138 candidate inventory: 135 modules / 930 module targets / 957 aggregate targets")
