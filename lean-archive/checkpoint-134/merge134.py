#!/usr/bin/env python3
"""Install checkpoint134 into an assembled checkpoint133 workspace."""
import argparse,re,hashlib
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument("workspace",type=Path);args=p.parse_args()
w=args.workspace;here=Path(__file__).resolve().parent
source=(here/"PathEvenPatternSymmetry.lean").read_bytes()
assert hashlib.sha256(source).hexdigest()=="4b8debd838c42a6e78eefb8eb509817b3a8e57a8e588deab12012ccab460110d"
name="PathEvenPatternSymmetry";target=w/"PathUAM"/(name+".lean")
root=w/"PathUAM.lean";audit=w/"audit-targets.txt"
assert not target.exists()
r=root.read_text();a=audit.read_text().splitlines();s=source.decode("utf-8")
rx=r"^#print axioms (\S+)[ \t]*$"
ts=re.findall(rx,s,re.M);rt=re.findall(rx,r,re.M);imps=list(re.finditer(r"^import PathUAM\.(\w+)[ \t]*$",r,re.M))
assert len(imps)==131 and len(a)==898 and len(rt)==925
assert len(ts)==len(set(ts))==10 and not set(ts)&set(rt)
assert set(re.findall(r"^import PathUAM\.(\w+)",s,re.M))<={m[1] for m in imps}
assert not re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*axiom\s",s,re.M)
pos=imps[-1].end();r=r[:pos]+"\nimport PathUAM."+name+r[pos:]
r=r.rstrip()+"\n\n"+"\n".join("#print axioms "+t for t in ts)+"\n"
a += [name+" "+t for t in ts]
assert len(re.findall(rx,r,re.M))==935 and len(a)==908
target.write_bytes(source);root.write_text(r);audit.write_text("\n".join(a)+"\n")
assert len(list((w/"PathUAM").glob("*.lean")))==132
print("PASS checkpoint134 candidate inventory: 132 modules / 908 module targets / 935 aggregate targets")
