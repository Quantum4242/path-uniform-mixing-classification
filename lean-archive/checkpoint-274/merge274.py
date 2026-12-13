#!/usr/bin/env python3
from pathlib import Path
import re,sys
w=Path(sys.argv[1]);d=w/'PathUAM';root=w/'PathUAM.lean';audit=w/'audit-targets.txt'
name='PathGridPartII'
s=(Path(__file__).resolve().parent/(name+'.lean')).read_text()
r=root.read_text(encoding='utf-8-sig');a=audit.read_text(encoding='utf-8-sig').splitlines()
pat=r'^#print axioms (\S+)[ \t]*$'
names={p.stem for p in d.glob('*.lean')}
assert len(names)==360 and len(a)==8522 and len(re.findall(pat,r,re.M))==8549
ts=re.findall(pat,s,re.M)
assert name not in names and len(ts)==len(set(ts))==8 and not set(ts)&set(re.findall(pat,r,re.M))
assert set(re.findall(r'^import PathUAM\.(\w+)[ \t]*$',s,re.M))<=names
p,=d.glob('Path*TripleQ33Readout.lean')
old=p.read_text()
start='theorem uniform_thirty_two : Walk.UniformAverageMixing 32 := by'
assert old.count(start)==1
i=old.index(start)
j=old.index('\nend PathUAM.TripleQ33Readout',i)
body=old[i:j]
cut='  intro z\n'
assert body.count(cut)==1
pre,proof=body.split(cut)
assert 'apply TripleReadout.uniform_of_nonnegative_numerator' in pre
assert 'linarith only [hl,hpos]' in proof
newlemma='theorem numerator_pos (z : H 16) :\n    0<Correction.numerator (expectation 16) (trial 16) moment (normalizer 5) (pathTarget 16) z := by\n'+proof.rstrip()+'\n\n'
replacement=newlemma+pre+'  intro z\n  exact (numerator_pos z).le\n'
new=old[:i]+replacement+old[j:]
extra='PathUAM.TripleQ33Readout.numerator_pos'
assert extra not in set(re.findall(pat,old,re.M))
new=new.rstrip()+'\n#print axioms '+extra+'\n'
assert set(re.findall(pat,new,re.M))==set(re.findall(pat,old,re.M))|{extra}
for source in [s,new]:
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',source,re.M)
pos=list(re.finditer(r'^import PathUAM\.\w+[ \t]*$',r,re.M))[-1].end()
r=r[:pos]+'\nimport PathUAM.'+name+r[pos:]
r=r.rstrip()+'\n\n'+'\n'.join('#print axioms '+t for t in [extra]+ts)+'\n'
a.append(p.stem+' '+extra)
a.extend(name+' '+t for t in ts)
assert len(a)==8531 and len(re.findall(pat,r,re.M))==8558
p.write_text(new);(d/(name+'.lean')).write_text(s);root.write_text(r);audit.write_text('\n'.join(a)+'\n')
print('CP274: 361 modules / 8531 targets / 8558 aggregate targets')
