#!/usr/bin/env python3
from pathlib import Path
import re,sys
w=Path(sys.argv[1]); p=w/'PathUAM'/'PathEvenPrimeCompressed.lean'
s=p.read_text(); t=s
for a,b in [["  rw [he] at hs\n  simp only [Finset.sum_const,nsmul_eq_mul] at hs\n  change I.card≤2\n  omega","  have hbound : 2*I.card≤B.card := by\n    calc\n      2*I.card = ∑ _S∈I, (2:ℕ) := by simp [Nat.mul_comm]\n      _ ≤ ∑ S∈I,(B.filter (fun C => half C=S)).card := hs\n      _ = B.card := he\n  change I.card≤2\n  omega"]]:
    assert t.count(a)==1
    t=t.replace(a,b)
for rx in (r'^import .+$',r'^#print axioms .+$'):
    assert re.findall(rx,s,re.M)==re.findall(rx,t,re.M)
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
p.write_text(t)
print('PASS compressed partition cardinality repair')
