#!/usr/bin/env python3
from pathlib import Path
import hashlib,re,sys
w=Path(sys.argv[1]); src=w/'PathUAM'
edits={
'PathEvenReadCertificate': [('    by_cases hj : j<i','    by_cases hj : j < i')],
'PathEvenPrimeReconstruction': [('  rw [hm]\n  unfold primeUnit','  simp only [hm]\n  unfold primeUnit')]
}
out={}
for name,changes in edits.items():
    p=src/(name+'.lean'); raw=p.read_bytes()
    if name=='PathEvenReadCertificate':
        assert hashlib.sha256(raw).hexdigest()=='5156405c057b6dc024c8d9e13f9b937db3bb171ca1a7fd824b333826a43c55ba'
    s=raw.decode(); t=s
    for a,b in changes:
        assert t.count(a)==1,(name,a,t.count(a))
        t=t.replace(a,b)
    for rx in (r'^import .+$',r'^#print axioms .+$'):
        assert re.findall(rx,s,re.M)==re.findall(rx,t,re.M),name
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M),name
    out[p]=t
for p,t in out.items(): p.write_text(t); print('REPAIR',p.name)
print('PASS two focused repairs')
