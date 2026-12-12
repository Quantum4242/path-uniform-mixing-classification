from pathlib import Path
import re,sys
p=Path(sys.argv[1])/'PathUAM'/'PathEvenCentral35AntiTransport.lean'
s=p.read_text()
a='    (by decide) hw hz h0 ha\n  constructor'
b='    (by decide) hw hz h0 ha\n  change A 0 0=0 at h00\n  change ∀ i j, A i j=A i 0+A 0 j at hadd\n  change ∀ i, A (reflect 5 i) 0= -A i 0 at hr\n  change ∀ j, A 0 (reflect 7 j)= -A 0 j at hc\n  constructor'
assert s.count(a)==1
t=s.replace(a,b)
a='  have hR := EvenPureAxis.anti_axis_zero 2'
b='  change A 0 0=0 at ha0\n  change C 0 0=0 at hc0\n  change ∀ i, A (reflect 5 i) 0= -A i 0 at har\n  change ∀ i, C (reflect 5 i) 0= -C i 0 at hcr\n  change ∀ j, A 0 (reflect 7 j)= -A 0 j at has\n  change ∀ j, C 0 (reflect 7 j)= -C 0 j at hcs\n'+a
assert t.count(a)==1
t=t.replace(a,b)
assert re.findall(r'^#print axioms .+$',s,re.M)==re.findall(r'^#print axioms .+$',t,re.M)
p.write_text(t)
print('PASS normalized antisymmetric rewrites')
