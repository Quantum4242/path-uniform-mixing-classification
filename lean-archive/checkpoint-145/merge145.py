#!/usr/bin/env python3
from pathlib import Path
import sys,re,hashlib
w=Path(sys.argv[1]);here=Path(__file__).resolve().parent
name="PathEvenShiftMultiplicity"
source=(here/(name+".lean")).read_bytes()
assert hashlib.sha256(source).hexdigest()=="598e8916b0f6187f8346673b7926ed077696b3148ab537eea417bb8be0ba234a"
dst=w/"PathUAM"/(name+".lean")
root=w/"PathUAM.lean";audit=w/"audit-targets.txt"
assert not dst.exists()
r=root.read_text();a=audit.read_text().splitlines();s=source.decode("utf-8")
rx=r"^#print axioms (\S+)[ \t]*$"
ts=re.findall(rx,s,re.M);rt=re.findall(rx,r,re.M)
imps=list(re.finditer(r"^import PathUAM\.(\w+)[ \t]*$",r,re.M))
assert len(imps)==144 and len(a)==1078 and len(rt)==1105
assert len(ts)==len(set(ts))==6 and not set(ts)&set(rt)
assert set(re.findall(r"^import PathUAM\.(\w+)",s,re.M))<={m[1] for m in imps}
assert not re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*axiom\s",s,re.M)
pos=imps[-1].end();r=r[:pos]+"\nimport PathUAM."+name+r[pos:]
r=r.rstrip()+"\n\n"+"\n".join("#print axioms "+t for t in ts)+"\n"
a += [name+" "+t for t in ts]
assert len(re.findall(rx,r,re.M))==1111 and len(a)==1084
dst.write_bytes(source);root.write_text(r);audit.write_text("\n".join(a)+"\n")
assert len(list((w/"PathUAM").glob("*.lean")))==145
print("PASS checkpoint145 candidate inventory: 145 modules / 1084 module targets / 1111 aggregate targets")
