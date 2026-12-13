#!/usr/bin/env python3
"""CP256 repair actual CP254 energy namespace diagnostics."""
from pathlib import Path
import re,sys
p=Path(sys.argv[1])/'PathUAM/PathGridPathReadout.lean'
s=p.read_text()
assert s.count('EvenSpectrum.energy')==4
t=s.replace('EvenSpectrum.energy','EvenParity.energy')
assert re.findall(r'^#print axioms (\S+)',s,re.M)==re.findall(r'^#print axioms (\S+)',t,re.M)
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
p.write_text(t)
print('CP256 physical energy namespace corrected')
