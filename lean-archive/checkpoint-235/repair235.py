#!/usr/bin/env python3
"""CP235: CP231 Q35 audit: all 6 declarations axiom-clean,
but line 243 had an extra tactic after rw [h] closed the goal.
Remove exactly that tactic. No statement or audit inventory changes.
"""
from pathlib import Path
import sys,re
p,= (Path(sys.argv[1])/'PathUAM').glob('*Q35Mixing.lean')
s=p.read_text()
old='  rw [h]\n  decide +kernel\n\n#print axioms PathUAM.Q35.total_error_exact'
new='  rw [h]\n\n#print axioms PathUAM.Q35.total_error_exact'
assert s.count(old)==1
t=s.replace(old,new)
assert re.findall(r'^#print axioms (\S+)',s,re.M)==re.findall(r'^#print axioms (\S+)',t,re.M)
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
p.write_text(t)
print('PASS CP235 redundant tactic removed; original exact Q35 theorem preserved')
