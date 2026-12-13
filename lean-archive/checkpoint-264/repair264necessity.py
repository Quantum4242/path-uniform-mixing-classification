#!/usr/bin/env python3
"""CP264 explicit beta reduction before two coherence rewrites."""
from pathlib import Path
import re,sys
p=Path(sys.argv[1])/'PathUAM/PathNecessityLinear.lean';s=p.read_text();t=s
for a,b in [
('    rw [show t*(value r-value s)=','    change Real.cos (t*(value r-value s)) = Real.cos (t*(value s-value r))\n    rw [show t*(value r-value s)='),
('    rw [hv,hv,show t*','    change Real.cos (t*(value r.rev-value s.rev)) = Real.cos (t*(value r-value s))\n    rw [hv,hv,show t*')]:
    assert t.count(a)==1
    t=t.replace(a,b)
assert re.findall(r'^#print axioms (\S+)',s,re.M)==re.findall(r'^#print axioms (\S+)',t,re.M)
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
p.write_text(t)
print('CP264 explicit beta reduction for symmetric and reflected coherences')
