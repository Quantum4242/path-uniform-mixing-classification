from pathlib import Path
import re,sys
p=Path(sys.argv[1])/'PathUAM'/'PathEvenLargeMixedCount.lean'
s=p.read_text()
t,n=re.subn(r'\b([23568])\.choose\b',r'(\1:ℕ).choose',s)
assert n==12,n
assert re.findall(r'^#print axioms .+$',s,re.M)==re.findall(r'^#print axioms .+$',t,re.M)
p.write_text(t)
print('PASS twelve numeric projection syntax corrections')
