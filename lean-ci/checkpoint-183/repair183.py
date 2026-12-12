from pathlib import Path
import re,sys
w=Path(sys.argv[1])/'PathUAM'
p=w/'PathEvenCentral35.lean'
s=p.read_text()
a='def symCatalog : Finset Axis := Q35.shortAxes.toFinset.filter mixed'
b='instance mixedDecidable (x : Axis) : Decidable (mixed x) :=\n  inferInstanceAs (Decidable ((x.1 ≠ 0 ∨ x.2.1 ≠ 0) ∧\n    (x.2.2.1 ≠ 0 ∨ x.2.2.2.1 ≠ 0 ∨ x.2.2.2.2 ≠ 0)))\n\n'+a
assert s.count(a)==1
t=s.replace(a,b)
assert re.findall(r'^#print axioms .+$',s,re.M)==re.findall(r'^#print axioms .+$',t,re.M)
p.write_text(t)
print('PASS computable mixed-axis predicate instance')
