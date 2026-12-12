from pathlib import Path
import re,sys
p=Path(sys.argv[1])/'PathUAM'/'PathEvenCentral35Split.lean'
s=p.read_text()
edits=[('inverse_residue g 35 t _ _ (by omega) h0 ht he','inverse_residue g 35 t (idx m (i,true)).val (idx m (i,false)).val (by omega) h0 ht he'),('    rw [← full_term_sum]\n    simpa only [hterm] using hl','    change (∑ j∈support m (restrict c g t),term m (restrict c g t) j)=0\n    rw [← full_term_sum]\n    simpa only [hterm] using hl'),('    rw [← full_term_sum]\n    simpa only [hrest] using hr','    change (∑ j∈support m (remainder c g t),term m (remainder c g t) j)=0\n    rw [← full_term_sum]\n    simpa only [hrest] using hr')]
t=s
for a,b in edits:
    assert t.count(a)==1
    t=t.replace(a,b)
assert re.findall(r'^#print axioms .+$',s,re.M)==re.findall(r'^#print axioms .+$',t,re.M)
p.write_text(t)
print('PASS split explicit inverse arguments and term goals')
