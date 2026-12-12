#!/usr/bin/env python3
"""Install checkpoint136 after the 134 and 135 archive increments."""
from pathlib import Path
import sys,re,hashlib
w=Path(sys.argv[1]); here=Path(__file__).resolve().parent
name="PathEvenPatternOrbit"
source=(here/(name+".lean")).read_bytes()
assert hashlib.sha256(source).hexdigest()=="51171aebc3fd31905ae0cf120e0fddf719f7298347c429e442fa82bbed8297b8"
dst=w/"PathUAM"/(name+".lean")
root=w/"PathUAM.lean";audit=w/"audit-targets.txt"
assert not dst.exists()
r=root.read_text();a=audit.read_text().splitlines();s=source.decode("utf-8")
rx=r"^#print axioms (\S+)[ \t]*$"
ts=re.findall(rx,s,re.M);rt=re.findall(rx,r,re.M);imps=list(re.finditer(r"^import PathUAM\.(\w+)[ \t]*$",r,re.M))
assert len(imps)==133 and len(a)==915 and len(rt)==942
assert len(ts)==len(set(ts))==8 and not set(ts)&set(rt)
assert set(re.findall(r"^import PathUAM\.(\w+)",s,re.M))<={m[1] for m in imps}
assert not re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*axiom\s",s,re.M)
pos=imps[-1].end();r=r[:pos]+"\nimport PathUAM."+name+r[pos:]
r=r.rstrip()+"\n\n"+"\n".join("#print axioms "+t for t in ts)+"\n"
a += [name+" "+t for t in ts]
assert len(re.findall(rx,r,re.M))==950 and len(a)==923
dst.write_bytes(source);root.write_text(r);audit.write_text("\n".join(a)+"\n")
assert len(list((w/"PathUAM").glob("*.lean")))==134
print("PASS checkpoint136 candidate inventory: 134 modules / 923 module targets / 950 aggregate targets")
