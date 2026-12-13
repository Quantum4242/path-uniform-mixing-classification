#!/usr/bin/env python3
from pathlib import Path
import re,sys
p=Path(sys.argv[1])/'PathUAM/PathGridFullSupport.lean'
s=p.read_text()
old='  obtain ⟨z,⟨t,rfl⟩,ht⟩ := (Phase.dense_flow a).exists_mem_open hU hne'
new='  obtain ⟨t,ht⟩ := (Phase.dense_flow a).exists_mem_open hU hne'
assert s.count(old)==1
t=s.replace(old,new)
assert re.findall(r'^#print axioms (\S+)',s,re.M)==re.findall(r'^#print axioms (\S+)',t,re.M)
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
p.write_text(t)
