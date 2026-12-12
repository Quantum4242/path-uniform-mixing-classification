#!/usr/bin/env python3
from pathlib import Path
import re,sys
d=Path(sys.argv[1])/'PathUAM'
for suffix,nums in [('A',[1140,1227,1314]),('B',[1138,1225,1312])]:
    p=d/f'PathEvenCertificateValues{suffix}.lean'
    s=p.read_text()
    vals=sorted(set(re.findall(r'absP (\[[^\]]*\])',s)))
    eqs=[]
    for v in vals:
        xs=[int(x.strip().strip('()')) for x in v[1:-1].split(',') if x.strip()]
        if not any(x<0 for x in xs): continue
        rhs='['+','.join(str(abs(x)) for x in xs)+']'
        eqs.append(f'(show absP {v} = {rhs} from by decide +kernel)')
    assert eqs
    ls=s.splitlines()
    for n in reversed(nums):
        line=ls[n-1]
        print(p.name,n,line[:240])
        assert line.strip()=='_ = _ := by norm_num [value,absP,Int.natAbs] <;> ring',line
        indent=' '*(len(line)-len(line.lstrip()))
        ls[n-1]=indent+'_ = _ := by\n'+indent+'  simp only ['+', '.join(eqs)+'] <;>\n'+indent+'  norm_num [value,absP,Int.natAbs] <;> ring'
    t='\n'.join(ls)+'\n'
    assert re.findall(r'^theorem root_\d+[\s\S]*? := by$',s,re.M)==re.findall(r'^theorem root_\d+[\s\S]*? := by$',t,re.M)
    assert re.findall(r'^#print axioms .+$',s,re.M)==re.findall(r'^#print axioms .+$',t,re.M)
    p.write_text(t)
    print('PASS',p.name,'three targeted concrete absP normalizations',len(eqs))
