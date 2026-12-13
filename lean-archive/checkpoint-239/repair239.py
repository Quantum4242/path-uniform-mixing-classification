#!/usr/bin/env python3
"""CP239 fix the actual CP237 readout parser diagnostics.
The generic quadrature, bounded moment quadrature and grid_moments
already emitted clean axiom audits. Only the two mark bijections failed.
"""
from pathlib import Path
import re,sys
p=Path(sys.argv[1])/'PathUAM/PathReadoutBounds.lean'
s=p.read_text();t=s
for a,b,n in [('p.2<p.1','p.2 < p.1',1),('j<i','j < i',3),('i<j','i < j',2)]:
    assert t.count(a)==n,(a,t.count(a))
    t=t.replace(a,b)
assert re.findall(r'^#print axioms (\S+)',s,re.M)==re.findall(r'^#print axioms (\S+)',t,re.M)
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
p.write_text(t)
print('PASS CP239 spacing around order comparisons in readout bijections')
