from pathlib import Path
import sys,re
p=Path(sys.argv[1])/'PathUAM'/'PathEvenCentral35CompanionCount.lean'
s=p.read_text()
a='  rw [Finset.card_product] at H'
b='  have hprod : (A.product C).card=A.card*C.card := by\n    first | exact Finset.card_product A C | exact Finset.card_product | simp [Finset.card_product]\n  rw [hprod] at H'
assert s.count(a)==1
t=s.replace(a,b)
assert re.findall(r'^#print axioms .+$',s,re.M)==re.findall(r'^#print axioms .+$',t,re.M)
p.write_text(t)
print('PASS companion product cardinality repair')
