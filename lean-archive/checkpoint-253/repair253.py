#!/usr/bin/env python3
"""CP253 targeted repairs from CP247 common-dependency diagnostics."""
from pathlib import Path
import re,sys
w=Path(sys.argv[1])/'PathUAM'
def finish(p,s,t):
    assert s!=t
    assert re.findall(r'^#print axioms (\S+)',s,re.M)==re.findall(r'^#print axioms (\S+)',t,re.M)
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
    p.write_text(t);print('PATCH',p.name)
p=w/'PathEvenFinitePilot.lean';s=p.read_text();t=s
a='attribute [local reducible] sectorSize\n'
assert t.count(a)==1
t=t.replace(a,'')
for q,n,k,rows in [(20,5,2,16),(28,7,1,24)]:
    a=t.index(f'namespace q{q}_b0');z=t.index(f'end q{q}_b0',a)
    block=t[a:z]
    entries=', '.join(f'family ({i})' for i in range(-k,k+1))
    old=f'''  · intro hc
    rw [frequency_kernel]
    change c ∈ ({{{entries}}} : Finset (Fin {n} → ℤ)) at hc
    simp only [Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with {'|'.join(['h']*(2*k+1))}
    all_goals rw [h]
    all_goals decide +kernel'''
    new=f'''  · intro hc
    have hmat (u : Fin {n} → ℤ) (hu : u ∈ R) :
        ∀ i : Fin {rows}, (∑ j : Fin {n}, M i j * u j) = 0 := by
      change u ∈ ({{{entries}}} : Finset (Fin {n} → ℤ)) at hu
      simp only [Finset.mem_insert,Finset.mem_singleton] at hu
      rcases hu with {'|'.join(['rfl']*(2*k+1))}
      all_goals decide +kernel
    exact (frequency_kernel c).mpr (hmat c hc)'''
    assert block.count(old)==1,(q,block.count(old))
    t=t[:a]+block.replace(old,new)+t[z:]
finish(p,s,t)
p=w/'PathEvenFiniteLookup.lean';s=p.read_text()
a='  exact_mod_cast he.trans hf.symm'
b='''  have hc : (scaledCoeff b v : ℝ) =
      (iNumerator n b 8 (liftKey (key v)) : ℝ) := he.trans hf.symm
  exact (Int.cast_injective (α := ℝ)) hc'''
assert s.count(a)==1
finish(p,s,s.replace(a,b))
p=w/'PathEvenSmallBudget.lean';s=p.read_text()
a='noncomputable section'
b='''-- The constructor-name style linter times out on the large finite expressions.
-- The kernel proof and all named axiom audits remain enabled.
set_option linter.constructorNameAsVariable false
noncomputable section'''
assert s.count(a)==1
finish(p,s,s.replace(a,b))
print('CP253 finite membership and cast repairs installed; no audit targets removed')
