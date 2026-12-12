from pathlib import Path
import re,sys
p=Path(sys.argv[1])/'PathUAM'/'PathEvenNoncentral35Packing.lean'
s=p.read_text()
edits=[('(fun j hj => (Finset.mem_filter.mp hj).2) ht hne','(fun j hj => (Finset.mem_filter.mp hj).2) (Nat.ne_of_gt ht) hne'),('hs 35 g u hn (by omega) hu rfl','hs 35 g u hn (by omega) (Nat.ne_of_gt hu) rfl')]
t=s
for a,b in edits:
    assert t.count(a)==1
    t=t.replace(a,b)
assert re.findall(r'^#print axioms .+$',s,re.M)==re.findall(r'^#print axioms .+$',t,re.M)
p.write_text(t)
print('PASS two explicit nonzero hypotheses')
