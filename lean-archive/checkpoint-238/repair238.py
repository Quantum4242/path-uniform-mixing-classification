#!/usr/bin/env python3
"""CP238 actual CP234 common finite-search diagnostics.
Make the list's domain Nat explicit and pin the supremum function.
No change to the search or proof statements.
"""
from pathlib import Path
import sys,re
p=Path(sys.argv[1])/'PathUAM/PathEvenFiniteSearch.lean'
s=p.read_text();t=s
pairs=[
    ('(List.range (2*B+1)).map (fun k => (k:ℤ)-(B:ℤ))',
     '(List.range (2*B+1)).map (fun k : ℕ => (k:ℤ)-(B:ℤ))'),
    ('  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht',
     '  unfold choices at ht\n  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht'),
    ('  refine List.mem_map.mpr ⟨(t+(B:ℤ)).toNat, List.mem_range.mpr (by omega),?_⟩\n  omega',
     '''  unfold choices
  have hbound : (t+(B:ℤ)).toNat < 2*B+1 := by omega
  refine List.mem_map.mpr ⟨(t+(B:ℤ)).toNat,List.mem_range.mpr hbound,?_⟩
  change ((t+(B:ℤ)).toNat:ℤ)-(B:ℤ)=t
  omega'''),
    ('    exact Finset.le_sup hj',
     '''    change (A i j).natAbs ≤ Finset.univ.sup (fun l : Fin d => (A i l).natAbs)
    exact Finset.le_sup (f:=fun l : Fin d => (A i l).natAbs) hj''')]
for a,b in pairs:
    assert t.count(a)==1,(a,t.count(a))
    t=t.replace(a,b)
assert re.findall(r'^#print axioms (\S+)',s,re.M)==re.findall(r'^#print axioms (\S+)',t,re.M)
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
p.write_text(t)
print('PASS CP238 finite search domain and supremum inference repairs')
