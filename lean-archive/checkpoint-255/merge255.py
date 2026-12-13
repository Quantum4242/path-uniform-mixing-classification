#!/usr/bin/env python3
"""CP255: refactor original spectral proof to expose the exact gap moments.
Preserve the previous theorem and its audit, add the gap transport and
four actual odd-grid interface theorems. No repeated spectral computation.
"""
from pathlib import Path
import re,sys
w=Path(sys.argv[1]);d=w/'PathUAM';root=w/'PathUAM.lean';audit=w/'audit-targets.txt'
r=root.read_text(encoding='utf-8-sig');a=audit.read_text(encoding='utf-8-sig').splitlines()
pat=r'^#print axioms (\S+)[ \t]*$'
names={p.stem for p in d.glob('*.lean')}
assert len(names)==336 and len(a)==8432 and len(re.findall(pat,r,re.M))==8459
oldname='PathZZZZZSpectrumReadout';p=d/(oldname+'.lean');s=p.read_text()
start=s.index('theorem uniform_of_odd_moments (k : ℕ)')
stop=s.index('\ntheorem five_seven_uniform',start)
block=s[start:stop]
assert block.count('    Walk.UniformAverageMixing (2*m) := by')==1
assert block.count('  apply uniform_of_gap_moments k t w hm\n  intro r s')==1
gap=block.replace('theorem uniform_of_odd_moments','theorem gap_moments_of_odd_moments',1).replace(
'    Walk.UniformAverageMixing (2*m) := by',
'''    ∀ r s : Fin (2*m), ∑ a, (w a : ℝ) * Real.cos (t a * (value r-value s)) =
      targetGram r s := by''',1).replace('  apply uniform_of_gap_moments k t w hm\n  intro r s','  intro r s',1)
head=block.split(' := by',1)[0]
wrapper=head+''' := by
  exact uniform_of_gap_moments k t w hm (gap_moments_of_odd_moments k t w hm hy)
'''
t=s[:start]+gap+'\n'+wrapper+s[stop:]
target='PathUAM.OddSpectrum.gap_moments_of_odd_moments'
assert target not in re.findall(pat,s,re.M)
t=t.rstrip()+'\n#print axioms '+target+'\n'
assert set(re.findall(pat,t,re.M))==set(re.findall(pat,s,re.M))|{target}
p.write_text(t);a.append(oldname+' '+target);r=r.rstrip()+'\n#print axioms '+target+'\n'
name='PathGridOddTransport';src=(Path(__file__).resolve().parent/(name+'.lean')).read_text()
ts=re.findall(pat,src,re.M)
assert name not in names and len(ts)==len(set(ts))==4 and not set(ts)&set(re.findall(pat,r,re.M))
assert set(re.findall(r'^import PathUAM\.(\w+)[ \t]*$',src,re.M))<=names
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t+'\n'+src,re.M)
pos=list(re.finditer(r'^import PathUAM\.\w+[ \t]*$',r,re.M))[-1].end()
r=r[:pos]+'\nimport PathUAM.'+name+r[pos:]
r=r.rstrip()+'\n\n'+'\n'.join('#print axioms '+x for x in ts)+'\n'
a.extend(name+' '+x for x in ts)
assert len(a)==8437 and len(re.findall(pat,r,re.M))==8464
(d/(name+'.lean')).write_text(src);root.write_text(r);audit.write_text('\n'.join(a)+'\n')
print('CP255: 337 modules / 8437 targets / 8464 aggregate targets')
