#!/usr/bin/env python3
"""CP237 repairs actual CP233 pilot diagnostics, preserving all targets."""
from pathlib import Path
import re,sys
w=Path(sys.argv[1])/'PathUAM'
def finish(p,s,t):
    assert t!=s
    assert re.findall(r'^#print axioms (\S+)',s,re.M)==re.findall(r'^#print axioms (\S+)',t,re.M)
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
    p.write_text(t);print('PATCH',p.name)
p=w/'PathEvenPhysicalTarget.lean';s=p.read_text();t=s
assert t.count('simp [extend,h')==3
t=t.replace('simp [extend,h','simp [EvenGlobalCover.extend,h')
finish(p,s,t)
p=w/'PathEvenFinitePilot.lean';s=p.read_text();t=s
for q,n,k in [(20,5,2),(28,7,1)]:
    a=t.index(f'namespace q{q}_b0');z=t.index(f'end q{q}_b0',a)
    block=t[a:z]
    old='      simp [OddMoments.weight,family,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ] at hw'
    new=f'''      change (∑ i : Fin {n}, (family t i).natAbs)≤10 at hw
      simp [family,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Int.natAbs_neg] at hw'''
    assert block.count(old)==1;block=block.replace(old,new)
    old='    interval_cases t <;> simp [R]'
    new='    have hlo := hb.1\n    have hhi := hb.2\n    interval_cases t <;> decide +kernel'
    assert block.count(old)==1;block=block.replace(old,new)
    old='    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hc\n    rcases hc with '+ '|'.join(['rfl']*(2*k+1))+'\n    all_goals decide +kernel'
    entries=', '.join(f'family ({i})' for i in range(-k,k+1))
    new=f'''    change c ∈ ({{{entries}}} : Finset (Fin {n} → ℤ)) at hc
    simp only [Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with {'|'.join(['h']*(2*k+1))}
    all_goals rw [h]
    all_goals decide +kernel'''
    assert block.count(old)==1;block=block.replace(old,new)
    t=t[:a]+block+t[z:]
for q,n in [(20,4),(28,6)]:
    a=t.index(f'namespace q{q}_b1');z=t.index(f'end q{q}_b1',a)
    block=t[a:z]
    old='      fin_cases i\n'
    assert block.count(old)==1
    block=block.replace(old,'      change c i = (0:ℤ)\n      fin_cases i\n')
    old='    simp [R,hzero]\n  · intro hc\n    have hzero : c=0 := by simpa [R] using hc'
    new=f'''    rw [hzero]
    change (0 : Fin {n} → ℤ) ∈ ({{0}} : Finset (Fin {n} → ℤ))
    exact Finset.mem_singleton_self 0
  · intro hc
    change c ∈ ({{0}} : Finset (Fin {n} → ℤ)) at hc
    have hzero : c=0 := Finset.mem_singleton.mp hc'''
    assert block.count(old)==1;block=block.replace(old,new)
    t=t[:a]+block+t[z:]
finish(p,s,t)
print('PASS CP237 actual pilot/physical errors repaired')
