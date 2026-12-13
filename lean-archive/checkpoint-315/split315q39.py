#!/usr/bin/env python3
"""CP315 diagnostic-only q39 compilation boundaries.
Keep CP309 mathematical proof bodies and all original public statements.
Six independent k-specific weighted row blocks get explicit diagnostic
audit names. This development inventory is not the final 8552/8579 gate.
"""
from pathlib import Path
from collections import Counter
import sys,re
w=Path(sys.argv[1]);d=w/'PathUAM';root=w/'PathUAM.lean';audit=w/'audit-targets.txt'
p,=d.glob('Path*TripleQ39.lean')
name=p.stem;s=p.read_text();ns='PathUAM.TripleQ39'
pat=r'^#print axioms (\S+)[ \t]*$'
imp=r'^import PathUAM\.(\w+)[ \t]*$'
opts='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 20000000 in\n'
oldtargets=re.findall(pat,s,re.M)
assert oldtargets==[ns+'.'+x for x in ('extra_cover','vector_cost','ordinary_bound','uniform_thirty_eight')]
rows=[tuple(l.split()) for l in audit.read_text().splitlines() if l.strip()]
assert Counter(t for n,t in rows if n==name)==Counter(oldtargets)
r=root.read_text();rt=re.findall(pat,r,re.M)
assert len(rows)==8552 and len(rt)==8579
assert len(re.findall(r'^private theorem cp309_(?:diff|plus)_\d+_\d+ :',s,re.M))==228
def at(anchor):
    assert s.count(anchor)==1,anchor
    return s.index(anchor)
header=s[:at('/-- CRT inverse coordinates')]
assert 'namespace '+ns+'\n' in header
def start(kind,k):
    a=at(f'private theorem cp309_{kind}_{k}_0 :')
    assert s[a-len(opts):a]==opts
    return a-len(opts)
def top(kind):return at(f'private theorem cp309_{kind} (k : Fin 6)')
base=s[:start('diff',0)]
# Only symbols used outside the base file need public visibility.
for kind,n in [
 ('def','scaledList'),('theorem','free_scaled'),('theorem','scaled_dead'),
 ('def','residual'),('def','residualZero'),('theorem','zero_dead'),
 ('def','cp301Endpoint'),('def','cp301Weight'),('abbrev','cp309Weighted'),
 ('theorem','cp309_abs_of_weighted')]:
    old=f'private {kind} {n} '
    assert base.count(old)==1,old
    base=base.replace(old,f'{kind} {n} ',1)
def finish(t,targets):
    return t.rstrip()+'\n\nend '+ns+'\n'+''.join('#print axioms '+x+'\n' for x in targets)
def newfile(n,t):
    f=d/(n+'.lean');assert not f.exists();f.write_text(t)
baseName=name+'Base'
newfile(baseName,finish(base,[oldtargets[0]]))
head='import PathUAM.'+baseName+'\n'+header
mods=[];aux=[]
for k in range(6):
    pieces=[];targets=[]
    for kind in ('diff','plus'):
        a=start(kind,k);b=start(kind,k+1) if k<5 else top(kind)
        block=s[a:b]
        assert len(re.findall(r'^private theorem cp309_'+kind+r'_'+str(k)+r'_\d+ :',block,re.M))==19
        anchor=f'private theorem cp309_{kind}_{k} (i : Fin 19)'
        assert block.count(anchor)==1
        pieces.append(block.replace(anchor,anchor.replace('private theorem','theorem'),1))
        targets.append(ns+f'.cp309_{kind}_{k}')
    mod=name+'Rows'+str(k)
    newfile(mod,finish(head+'\n'.join(pieces),targets))
    mods.append(mod);aux.extend((mod,t) for t in targets)
# The two top dispatchers and everything after the second remain unchanged.
final=''.join('import PathUAM.'+m+'\n' for m in mods)+head+s[top('diff'):start('plus',0)]+s[top('plus'):]
final=final.replace('#print axioms '+oldtargets[0]+'\n','',1)
assert re.findall(pat,final,re.M)==oldtargets[1:]
p.write_text(final)
rows=[(baseName if n==name and t==oldtargets[0] else n,t) for n,t in rows]+aux
pos=list(re.finditer(imp,r,re.M))[-1].end()
r=r[:pos]+''.join('\nimport PathUAM.'+m for m in [baseName,*mods])+r[pos:]
r=r.rstrip()+'\n'+''.join('#print axioms '+t+'\n' for _,t in aux)
assert len(rows)==8564 and len(set(t for _,t in rows))==8564
assert Counter(re.findall(pat,r,re.M))==Counter(rt+[t for _,t in aux])
names={f.stem for f in d.glob('*.lean')}
assert len(names)==372 and names==set(re.findall(imp,r,re.M))=={n for n,t in rows}
for n in [name,baseName,*mods]:
    t=(d/(n+'.lean')).read_text()
    assert Counter(re.findall(pat,t,re.M))==Counter(t for m,t in rows if m==n)
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
root.write_text(r);audit.write_text(''.join(n+' '+t+'\n' for n,t in rows))
print('CP315 q39 diagnostic boundaries: 1 base, 6 independent weighted row units, 1 final; 4 original + 12 auxiliary targets; no mathematical certification')
