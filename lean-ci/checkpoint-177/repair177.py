from pathlib import Path
import re,sys
p=Path(sys.argv[1])/'PathUAM'/'PathEvenLargeSymMask.lean'
s=p.read_text()
a='exact hi ((congrArg Prod.fst (OddCyclicLift.idx_injective n h)) ▸ hj)'
b='apply hi\n      have he : i=j := congrArg Prod.fst (OddCyclicLift.idx_injective n h)\n      rw [he]; exact hj'
assert s.count(a)==2
t=s.replace(a,b)
for x,y in [('by simp [CentralMixed.active,a,hi]','by simpa [CentralMixed.active,a] using hi'),('by simp [CentralMixed.active,b,hj]','by simpa [CentralMixed.active,b] using hj')]:
    assert t.count(x)==1
    t=t.replace(x,y)
assert re.findall(r'^#print axioms .+$',s,re.M)==re.findall(r'^#print axioms .+$',t,re.M)
p.write_text(t)
print('PASS mask equality and active-axis elaboration repairs')
