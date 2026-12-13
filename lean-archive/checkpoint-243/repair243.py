#!/usr/bin/env python3
"""CP243: use the actual pinned Finsupp summation lemma.
Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
Mathlib/Algebra/BigOperators/Finsupp/Basic.lean:
Finsupp.finsetSum_apply S f a.
"""
from pathlib import Path
import re,sys
p=Path(sys.argv[1])/'PathUAM/PathLindemannAlgebraicPart.lean'
s=p.read_text()
a='  rw [coe_classSumBasis, mul_sum, AddMonoidAlgebra.coeff_sum]'
b='  rw [coe_classSumBasis, mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]'
assert s.count(a)==1
t=s.replace(a,b)
assert re.findall(r'^#print axioms (\S+)',s,re.M)==re.findall(r'^#print axioms (\S+)',t,re.M)
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
p.write_text(t)
print('CP243 pinned Finsupp sum evaluation repair installed')
