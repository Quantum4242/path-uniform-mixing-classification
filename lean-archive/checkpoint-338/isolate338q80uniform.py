#!/usr/bin/env python3
"""CP338 candidate: isolate q80 uniform from unrelated q98/q100/q110 readouts.
Run after CP278 and CP310 on a workspace with certified q80 wrapper variants.
Only q80 proof dispatch and import boundaries change. Not yet Lean-tested."""
from pathlib import Path
from collections import Counter
import re,sys
w=Path(sys.argv[1]); d=w/'PathUAM'; root=w/'PathUAM.lean'; audit=w/'audit-targets.txt'
name='PathEvenFiniteGapCases2'; mod=name+'Q80'; p=d/(name+'.lean')
s=p.read_text(); r=root.read_text(); rows=[tuple(l.split()) for l in audit.read_text().splitlines() if l.strip()]
imp=r'^import PathUAM\.(\w+)[ \t]*$'; pat=r'^#print axioms (\S+)[ \t]*$'
ns='PathUAM.EvenFiniteInteger.Certificates'; target=ns+'.q80.uniform'
blocks=list(re.finditer(r'^namespace (q\d+)\n[\s\S]*?^end \1[ \t]*\n',s,re.M))
assert [int(m[1][1:]) for m in blocks]==[80,98,100,110]
q=blocks[0]; head=s[:q.start()]
assert re.findall(pat,s,re.M)==[ns+'.q'+str(x)+'.uniform' for x in (80,98,100,110)]
assert [(n,t) for n,t in rows if t==target]==[(name,target)]
# Both wrappers already import their reconstruction source. Narrow any
# redundant aggregate imports too, but never alter shared dependency bodies.
def keep(m):
    n=m[1]
    if re.fullmatch(r'PathEvenFiniteGapQ\d+B[01]',n):
        return m[0] if n in ('PathEvenFiniteGapQ80B0','PathEvenFiniteGapQ80B1') else ''
    if re.fullmatch(r'PathEvenFiniteCases2Q\d+B[01]',n):
        return m[0] if n=='PathEvenFiniteCases2Q80B1' else ''
    return m[0]
h=re.sub(imp,keep,head,flags=re.M)
assert {'PathEvenFiniteGapQ80B0','PathEvenFiniteGapQ80B1'}<=set(re.findall(imp,h,re.M))
anchor='open EvenSectorFourier EvenGlobalCover EvenParity'
assert h.count(anchor)==1
h=h.replace(anchor,anchor+'\nattribute [local irreducible] finiteGap',1)
body=q[0]
patt=r'(?m)^(    · exact q80_b[01]\.positive_gap)$'
body,n=re.subn(patt,lambda m:'    · simp only [R]\n      exact '+m[1].split('exact ',1)[1],body)
assert n==2
out=h+body+'\nend '+ns+'\n#print axioms '+target+'\n'
assert re.findall(pat,out,re.M)==[target]
rem=s[:q.start()]+s[q.end():]
rem,n=re.subn(r'(?m)^#print axioms '+re.escape(target)+r'[ \t]*\n?','',rem)
assert n==1
i=list(re.finditer(imp,rem,re.M))[-1].end()
rem=rem[:i]+'\nimport PathUAM.'+mod+rem[i:]
assert re.findall(pat,rem,re.M)==[ns+'.q'+str(x)+'.uniform' for x in (98,100,110)]
i=list(re.finditer(imp,r,re.M))[-1].end(); rr=r[:i]+'\nimport PathUAM.'+mod+r[i:]
aa=[(mod if t==target else n,t) for n,t in rows]
assert Counter(t for n,t in aa)==Counter(t for n,t in rows)
assert re.findall(pat,rr,re.M)==re.findall(pat,r,re.M)
guard=r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s'
assert all(not re.search(guard,t,re.M) for t in (out,rem))
assert not (d/(mod+'.lean')).exists()
p.write_text(rem); (d/(mod+'.lean')).write_text(out); root.write_text(rr)
audit.write_text(''.join(n+' '+t+'\n' for n,t in aa))
assert set(re.findall(imp,rr,re.M))=={f.stem for f in d.glob('*.lean')}=={n for n,t in aa}
print('CP338 isolated q80 original uniform target; CP332 proved dispatch pattern; no Lean certification')
