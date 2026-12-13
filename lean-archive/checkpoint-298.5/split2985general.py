#!/usr/bin/env python3
"""CP298.5: separate original finite-sector kernel obligations.
Run after CP278, not CP284. Keep each declaration byte-identical.
"""
from pathlib import Path
from collections import Counter
import re,sys
w=Path(sys.argv[1]);d=w/'PathUAM';root=w/'PathUAM.lean';audit=w/'audit-targets.txt'
q,b=map(int,sys.argv[2:4]); assert b in (0,1)
sector=f'q{q}_b{b}'
name=f'PathEvenFiniteGapQ{q}B{b}'
p=d/(name+'.lean');s=p.read_text()
ns='PathUAM.EvenFiniteInteger.Certificates.'+sector
pat=r'^#print axioms (\S+)[ \t]*$'
imp=r'^import PathUAM\.(\w+)[ \t]*$'
r=root.read_text();a=[tuple(l.split()) for l in audit.read_text().splitlines() if l.strip()]
orig=Counter(t for n,t in a)
targets=re.findall(pat,s,re.M)
expected=['checked_coefficients','coverage','valid','target_checked','positive_integer','positive_gap']
assert targets==[ns+'.'+t for t in expected]
start=s.index('def keys :')
end=s.index('\nend '+sector,start)
head=s[:start];body=s[start:end]
pattern=r'(?m)^(?:set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n)?theorem (\w+)\b'
ms=list(re.finditer(pattern,body))
assert [m[1] for m in ms]==expected
defs=body[:ms[0].start()]
decl={m[1]:body[m.start():ms[i+1].start() if i+1<len(ms) else len(body)] for i,m in enumerate(ms)}
assert defs+''.join(decl[t] for t in expected)==body
base=name+'Base';coeff=name+'Coeff';cover=name+'Cover';pos=name+'Pos'
parts={base:([],defs+decl['target_checked'],['target_checked']),
       coeff:([base],decl['checked_coefficients'],['checked_coefficients']),
       cover:([base],decl['coverage'],['coverage']),
       pos:([base],decl['positive_integer'],['positive_integer']),
       name:([base,coeff,cover,pos],decl['valid']+decl['positive_gap'],['valid','positive_gap'])}
newnames=set(parts)-{name}
assert not any((d/(n+'.lean')).exists() for n in newnames)
ip=list(re.finditer(imp,head,re.M))[-1].end()
owners={}
for mod,(imports,content,ts) in parts.items():
    t=head[:ip]+''.join('\nimport PathUAM.'+n for n in imports)+head[ip:]+content.rstrip()+'\n\nend '+sector+'\nend PathUAM.EvenFiniteInteger.Certificates\n'+''.join('#print axioms '+ns+'.'+x+'\n' for x in ts)
    assert re.findall(pat,t,re.M)==[ns+'.'+x for x in ts]
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
    for x in ts:owners[ns+'.'+x]=mod
    (d/(mod+'.lean')).write_text(t)
assert set(owners)==set(targets)
ip=list(re.finditer(imp,r,re.M))[-1].end()
rr=r[:ip]+''.join('\nimport PathUAM.'+n for n in sorted(newnames))+r[ip:]
aa=[(owners.get(t,n),t) for n,t in a]
assert Counter(t for n,t in aa)==orig and re.findall(pat,rr,re.M)==re.findall(pat,r,re.M)
assert set(re.findall(imp,rr,re.M))=={p.stem for p in d.glob('*.lean')}=={n for n,t in aa}
root.write_text(rr);audit.write_text(''.join(n+' '+t+'\n' for n,t in aa))
print('CP298.5',sector,': 3 independent obligations; 4 diagnostic units added; unchanged theorem inventory')
