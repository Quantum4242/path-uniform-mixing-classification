#!/usr/bin/env python3
"""CP251 fix the one actual CP250 diagnostic and guard grid density proof."""
from pathlib import Path
import re,sys
w=Path(sys.argv[1])/'PathUAM'
def edit(name,changes):
    p=w/(name+'.lean');s=p.read_text();t=s
    for a,b in changes:
        assert t.count(a)==1,(name,a,t.count(a))
        t=t.replace(a,b)
    assert re.findall(r'^#print axioms (\S+)',s,re.M)==re.findall(r'^#print axioms (\S+)',t,re.M)
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
    p.write_text(t)
edit('PathGridMeasure',[
('''  have hc : IsClosed ((LinearMap.ker D.toLinearMap : Submodule ℂ _) : Set _) :=
    isClosed_eq D.continuous continuous_const''',
'''  have hc : IsClosed (↑(LinearMap.ker D.toLinearMap) : Set C(Phase.group a, ℂ)) := by
    change IsClosed {g : C(Phase.group a, ℂ) | D g = (0 : ℂ)}
    exact isClosed_eq D.continuous continuous_const''')])
edit('PathGridDensity',[
('''      rw [hall z.val]
      rfl''','''      rw [hall z.val] <;> rfl''')])
print('CP251 fixed explicit closed-kernel set type and redundant tactic risk')
