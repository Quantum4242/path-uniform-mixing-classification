#!/usr/bin/env python3
"""CP247 fixes from the actual CP242 common-dependency audit."""
from pathlib import Path
import re,sys
w=Path(sys.argv[1])/'PathUAM'
def edit(name,changes):
    p=w/(name+'.lean');s=p.read_text();t=s
    for a,b,n in changes:
        assert t.count(a)==n,(name,a,t.count(a),n)
        t=t.replace(a,b)
    assert re.findall(r'^#print axioms (\S+)',s,re.M)==re.findall(r'^#print axioms (\S+)',t,re.M)
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
    p.write_text(t);print('PATCH',name)
edit('PathEvenFinitePilot',[
    ('open EvenParity EvenGlobalCover','open EvenParity EvenGlobalCover\nattribute [local reducible] EvenParity.sectorSize',1),
    ('  change (Fin 5 → ℤ) at c\n','',1),
    ('  change (Fin 7 → ℤ) at c\n','',1)])
edit('PathEvenFiniteLookup',[
    ('simp [read,freeHit,hv]','simp [EvenFourier.read,freeHit,hv]',1),
    ('simp [read,h0,hp,hm]','simp [EvenFourier.read,h0,hp,hm]',1),
    ('theorem scaledCoeff_key','set_option maxHeartbeats 8000000 in\nset_option maxRecDepth 10000 in\ntheorem scaledCoeff_key',1)])
edit('PathEvenSmallBudget',[
    ('/-- Use the actual correction gap, without the dimension-35 universal\nenvelope or the fixed 14500000 slack. -/\nset_option maxHeartbeats 8000000 in\nset_option maxRecDepth 10000 in','set_option maxHeartbeats 8000000 in\nset_option maxRecDepth 10000 in\n/-- Use the actual correction gap, without the dimension-35 universal\nenvelope or the fixed 14500000 slack. -/',1)])
print('CP247 candidate repair installed; audit inventory unchanged')
