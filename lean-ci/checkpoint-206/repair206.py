from pathlib import Path
import sys,re
p=Path(sys.argv[1])/'PathUAM'/'PathEvenActualFamilies.lean'
s=p.read_text()
a="    subst t'\n    exact hD"
b="    subst t'\n    simpa only [hcent] using hD"
assert s.count(a)==1
t=s.replace(a,b)
assert re.findall(r'^#print axioms .+$',s,re.M)==re.findall(r'^#print axioms .+$',t,re.M)
p.write_text(t)
print('PASS explicit common half-spacing transport')
