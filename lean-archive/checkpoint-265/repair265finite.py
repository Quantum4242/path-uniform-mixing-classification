#!/usr/bin/env python3
"""CP265 split concrete quotient vectors into separately elaborated columns.
No coefficient changes; the same kernel polynomial identities are checked.
"""
from pathlib import Path
import re,sys
w=Path(sys.argv[1])/'PathUAM'
count=0
for p in sorted(w.glob('PathEvenFiniteCases*.lean')):
    s=p.read_text()
    def patch(m):
        global count
        n=int(m[1]);entries=m[2].split(',')
        assert len(entries)==n,(p.name,n,len(entries))
        names=[f'quotientCol{i}' for i in range(n)]
        defs=''.join(f'set_option maxHeartbeats 0 in\nprivate def {name} : ℚ[X] := {v}\n' for name,v in zip(names,entries))
        count+=1
        return defs+f'def Q : Fin {n} → ℚ[X] := !['+','.join(names)+']'
    # Keep each sector namespace local to its own definitions.
    blocks=re.split(r'(?=namespace q\d+_b\d+\n)',s)
    for i,block in enumerate(blocks):
        m=re.search(r'^def Q : Fin (\d+) → ℚ\[X\] := !\[(.*)\]$',block,re.M)
        if not m:continue
        n=int(m[1]);t=re.sub(r'^def Q : Fin (\d+) → ℚ\[X\] := !\[(.*)\]$',patch,block,flags=re.M)
        assert t.count('norm_num [M,Q,')==1
        t=t.replace('norm_num [M,Q,','norm_num [M,Q,'+','.join(f'quotientCol{j}' for j in range(n))+',')
        blocks[i]=t
    t=''.join(blocks)
    assert t!=s
    assert re.findall(r'^#print axioms (\S+)',s,re.M)==re.findall(r'^#print axioms (\S+)',t,re.M)
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
    p.write_text(t);print('PATCH',p.name)
assert count==22,count
print('CP265: all 22 concrete quotient vectors split; exact coefficients unchanged')
