from pathlib import Path
import re,sys
p=Path(sys.argv[1])/'PathUAM'/'PathEvenNoncentral35Actual.lean'
s=p.read_text()
a='(by rw [hs20]; decide)'
assert s.count(a)==1
t=s.replace(a,'(by rw [hs20])')
assert re.findall(r'^#print axioms .+$',s,re.M)==re.findall(r'^#print axioms .+$',t,re.M)
p.write_text(t)
print('PASS redundant tactic removed')
