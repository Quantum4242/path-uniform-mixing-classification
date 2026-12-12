#!/usr/bin/env python3
"""Install checkpoint135 after merge134 in a checkpoint133 workspace."""
from pathlib import Path
import sys,re,hashlib
w=Path(sys.argv[1]); here=Path(__file__).resolve().parent
name="PathEvenMarkCoverage"
source=(here/(name+".lean")).read_bytes()
assert hashlib.sha256(source).hexdigest()=="f499e8b78065243411c7aac7b8f827c2dca999e5fbd617a724eead4e259df5f6"
target=w/"PathUAM"/(name+".lean")
root=w/"PathUAM.lean"; audit=w/"audit-targets.txt"
assert not target.exists()
r=root.read_text(); a=audit.read_text().splitlines(); s=source.decode("utf-8")
rx=r"^#print axioms (\S+)[ \t]*$"
ts=re.findall(rx,s,re.M); rt=re.findall(rx,r,re.M)
imps=list(re.finditer(r"^import PathUAM\.(\w+)[ \t]*$",r,re.M))
assert len(imps)==132 and len(a)==908 and len(rt)==935
assert len(ts)==len(set(ts))==7 and not set(ts)&set(rt)
assert set(re.findall(r"^import PathUAM\.(\w+)",s,re.M))<={m[1] for m in imps}
assert not re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*axiom\s",s,re.M)
pos=imps[-1].end(); r=r[:pos]+"\nimport PathUAM."+name+r[pos:]
r=r.rstrip()+"\n\n"+"\n".join("#print axioms "+t for t in ts)+"\n"
a += [name+" "+t for t in ts]
assert len(re.findall(rx,r,re.M))==942 and len(a)==915
target.write_bytes(source); root.write_text(r); audit.write_text("\n".join(a)+"\n")
assert len(list((w/"PathUAM").glob("*.lean")))==133
print("PASS checkpoint135 candidate inventory: 133 modules / 915 module targets / 942 aggregate targets")
