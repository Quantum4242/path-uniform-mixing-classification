from pathlib import Path
import re,sys
p=Path(sys.argv[1])/'PathUAM'/'PathEvenGlobalCover.lean'
s=p.read_text()
a='(by decide) (by decide) hw S B (fun i _ => i.isLt)'
b='(by decide) (by decide) hw S B (fun i => i.val) (fun i _ => i.isLt)'
assert s.count(a)==1
t=s.replace(a,b)
assert re.findall(r'^#print axioms .+$',s,re.M)==re.findall(r'^#print axioms .+$',t,re.M)
p.write_text(t)
print('PASS explicit exponent map in triple budget')
