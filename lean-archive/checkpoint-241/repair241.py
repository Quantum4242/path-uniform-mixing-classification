#!/usr/bin/env python3
"""CP241 candidate compatibility repair; apply after merge240.py."""
from pathlib import Path
import sys
p = Path(sys.argv[1]) / 'PathUAM' / 'PathLindemannAlgebraicPart.lean'
s = p.read_text()
a = "  rw [← classSumBasis_repr_apply_mk, Module.Basis.repr_self, Finsupp.single_apply]"
b = "  simp only [sum_apply, AddMonoidAlgebra.coeff_mul_single_apply, zero_add, mul_one]"
assert s.count(a) == 1 and s.count(b) == 1
s = s.replace(a, a + '\n  split_ifs with h <;> simp_all [eq_comm]')
s = s.replace(b, '  try' + b[1:])
p.write_text(s)
print('CP241 candidate repair installed; Lean audit required')
