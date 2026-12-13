#!/usr/bin/env python3
"""CP245 pinned Mathlib finite-subfamily compatibility repair."""
from pathlib import Path
import re,sys
p=Path(sys.argv[1])/'PathUAM/PathLindemannBasic.lean'
s=p.read_text()
a='linearIndependent_iff_linearIndepOn_finset.mpr'
b='linearIndependent_iff_finset_linearIndependent.mpr'
assert s.count(a)==1
t=s.replace(a,b)
assert re.findall(r'^#print axioms (\S+)',s,re.M)==re.findall(r'^#print axioms (\S+)',t,re.M)
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
p.write_text(t)
print('CP245 finite-subfamily compatibility repair installed')
