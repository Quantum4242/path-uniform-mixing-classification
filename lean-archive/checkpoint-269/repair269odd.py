#!/usr/bin/env python3
from pathlib import Path
import re,sys
d=Path(sys.argv[1])/'PathUAM'
p=d/'PathGridOddCertificates.lean'
s=p.read_text()
old='open OddMoments FreeMoments GeneralOddBudget'
assert s.count(old)==1
t=s.replace(old,old+' LargePrimeGap')
assert re.findall(r'^#print axioms (\S+)',s,re.M)==re.findall(r'^#print axioms (\S+)',t,re.M)
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
p.write_text(t)
