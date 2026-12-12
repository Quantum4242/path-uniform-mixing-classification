from pathlib import Path
import re,sys
w=Path(sys.argv[1])/'PathUAM'
p=w/'PathEvenLargePhysicalCount.lean'
s=p.read_text()
a='Finset.mem_univ _,by rw [hi]; exact hj'
b='Finset.mem_univ _,by change embed (modulus m) g k r hn hr i∈C; rw [hi]; exact hj'
assert s.count(a)==1
t=s.replace(a,b)
assert re.findall(r'^#print axioms .+$',s,re.M)==re.findall(r'^#print axioms .+$',t,re.M)
p.write_text(t)
print('PASS explicit embedding unfolding')
