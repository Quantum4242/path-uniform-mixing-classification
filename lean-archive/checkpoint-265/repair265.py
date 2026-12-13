#!/usr/bin/env python3
"""CP265 repair two actual incidence diagnostics, preserving audit targets."""
from pathlib import Path
import re,sys
p=Path(sys.argv[1])/'PathUAM/PathNecessityCosine.lean';s=p.read_text()
a='''  unfold incidence
  split_ifs <;> simp_all <;> grind'''
b='''  have hab' : a≠b := ne_of_lt hab
  have hij' : i≠j := ne_of_lt hij
  unfold incidence
  by_cases hia : i=a <;> by_cases hib : i=b <;>
    by_cases hja : j=a <;> by_cases hjb : j=b <;>
    simp only [hia,hib,hja,hjb,if_true,if_false] <;>
    split_ifs <;> norm_num <;> grind'''
assert s.count(a)==1
t=s.replace(a,b)
a='''  simp_rw [mul_assoc,incidence_offdiag _ _ _ _ (Subtype.property _) hij]'''
b='''  have ht (e : {e : Fin n × Fin n // e.1<e.2}) :
      w e*incidence e.val.1 e.val.2 i*incidence e.val.1 e.val.2 j =
      w e*(if e.val.1=i ∧ e.val.2=j then -1 else 0) := by
    rw [mul_assoc,incidence_offdiag _ _ _ _ e.property hij]
  simp_rw [ht]'''
assert t.count(a)==1
t=t.replace(a,b)
assert re.findall(r'^#print axioms (\S+)',s,re.M)==re.findall(r'^#print axioms (\S+)',t,re.M)
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
p.write_text(t)
print('CP265 explicit incidence cases and per-edge rewrite')
