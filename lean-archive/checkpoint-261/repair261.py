#!/usr/bin/env python3
"""CP261 fix the one CP256 Fin coercion diagnostic."""
from pathlib import Path
import re,sys
p=Path(sys.argv[1])/'PathUAM/PathGridEvenTransport.lean'
s=p.read_text()
a='    fun e => h (Fin.ext (congrArg Fin.val e))'
b='''    fun e => h (Fin.ext (show i.val=l.val from
      congrArg (fun r : Fin (2*m+1) => r.val) e))'''
assert s.count(a)==1
t=s.replace(a,b)
assert re.findall(r'^#print axioms (\S+)',s,re.M)==re.findall(r'^#print axioms (\S+)',t,re.M)
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
p.write_text(t)
print('CP261 explicit Fin (2*m+1) domain in congrArg')
