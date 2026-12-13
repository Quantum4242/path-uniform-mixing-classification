#!/usr/bin/env python3
"""CP242 guarded candidate fixes from CP238 and CP241 compiler diagnostics.
Run after CP241. Preserve module inventory and all audit targets.
"""
from pathlib import Path
import re,sys
w=Path(sys.argv[1])/'PathUAM'
def finish(p,s,t):
    assert s!=t
    assert re.findall(r'^#print axioms (\S+)',s,re.M)==re.findall(r'^#print axioms (\S+)',t,re.M)
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
    p.write_text(t)
    print('PATCH',p.name)
for name,pairs in [["PathEvenFiniteInteger",[["  split <;> split <;> norm_num\n",""],["have he : asReal h 0=(n:ℝ) := by exact_mod_cast hz","have he : asReal h 0=(n:ℝ) := by\n        change ((h 0 : ℤ) : ℝ) = (n:ℝ)\n        exact_mod_cast hz"],["have he : asReal h 0≠(n:ℝ) := by exact_mod_cast hz","have he : asReal h 0≠(n:ℝ) := by\n        change ((h 0 : ℤ) : ℝ) ≠ (n:ℝ)\n        exact_mod_cast hz"],["  exact numerator_exact b v (bound v) hn (fun i => Finset.le_sup (Finset.mem_univ i))","  apply numerator_exact b v (bound v) hn\n  intro i\n  unfold bound\n  exact Finset.le_sup (f := fun j : Fin n => (v j).natAbs) (Finset.mem_univ i)"],["  exact pos_of_mul_pos_left hp hd.le","  exact pos_of_mul_pos_right hp hd.le"]]],["PathEvenSmallBudget",[["theorem exact_gap_of_pattern_counts","set_option maxHeartbeats 8000000 in\nset_option maxRecDepth 10000 in\ntheorem exact_gap_of_pattern_counts"]]],["PathLindemannAlgebraicPart",[["  try simp only [sum_apply, AddMonoidAlgebra.coeff_mul_single_apply, zero_add, mul_one]\n  classical\n  calc\n    _ = ∑ a ∈ c.carrier, (classSumBasis F R K).repr x (-c) := by\n      refine sum_congr rfl fun a ha ↦ ?_\n      rw [← classSumBasis_repr_apply_mk, ← ConjRootClass.mk_neg,\n        ConjRootClass.mem_carrier.mp (Set.mem_toFinset.mp ha)]\n    _ = _ := by simp [nsmul_eq_mul, mul_comm]","  classical\n  calc\n    (∑ a ∈ c.carrier.toFinset, (x.val * AddMonoidAlgebra.single a (1 : R)).coeff 0) =\n        ∑ a ∈ c.carrier.toFinset, (classSumBasis F R K).repr x (-c) := by\n      apply Finset.sum_congr rfl\n      intro a ha\n      simp only [AddMonoidAlgebra.coeff_mul_single_apply, zero_add, mul_one]\n      rw [← classSumBasis_repr_apply_mk, ← ConjRootClass.mk_neg,\n        ConjRootClass.mem_carrier.mp (Set.mem_toFinset.mp ha)]\n    _ = _ := by simp [nsmul_eq_mul, mul_comm]"]]]]:
    p=w/(name+'.lean');s=p.read_text();t=s
    for a,b in pairs:
        assert t.count(a)==1,(name,a,t.count(a))
        t=t.replace(a,b)
    finish(p,s,t)
p=w/'PathEvenFinitePilot.lean';s=p.read_text();t=s
for q,n in [(20,5),(28,7)]:
    a=t.index(f'namespace q{q}_b0');z=t.index(f'end q{q}_b0',a)
    block=t[a:z]
    old='  classical\n  constructor'
    assert block.count(old)==1
    block=block.replace(old,f'  change (Fin {n} → ℤ) at c\n  classical\n  constructor')
    t=t[:a]+block+t[z:]
finish(p,s,t)
print('CP242 candidate fixes installed; no new audit targets')
