#!/usr/bin/env python3
"""Raise proof-local elaboration limits for the final finite-sector wrapper.
Actual CP298.10 failures: valid maxRecDepth; positive_gap maxHeartbeats.
No theorem statement, proof tactic, or audit target is changed.
"""
from pathlib import Path
import re,sys
w=Path(sys.argv[1]);q,b=map(int,sys.argv[2:4])
assert b in (0,1)
p=w/'PathUAM'/f'PathEvenFiniteGapQ{q}B{b}.lean'
s=p.read_text()
opts='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'
t=s
for name in ('valid','positive_gap'):
    anchor='theorem '+name+' :'
    assert len(re.findall(r'^'+re.escape(anchor),t,re.M))==1,(q,b,name)
    assert opts+anchor not in t
    t=re.sub(r'^'+re.escape(anchor),opts+anchor,t,count=1,flags=re.M)
restored=t
for name in ('valid','positive_gap'):
    anchor=opts+'theorem '+name+' :'
    assert restored.count(anchor)==1
    restored=restored.replace(anchor,'theorem '+name+' :',1)
assert restored==s
assert re.findall(r'^#print axioms (\S+)',t,re.M)==re.findall(r'^#print axioms (\S+)',s,re.M)
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
p.write_text(t)
print('CP298.13',q,b,'increased local limits for valid and positive_gap; unchanged statements and proof terms')
