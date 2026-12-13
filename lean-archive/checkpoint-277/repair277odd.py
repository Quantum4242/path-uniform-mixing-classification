#!/usr/bin/env python3
"""Reuse the successful grid snapshot patches and expose the already proved q35 budget."""
from pathlib import Path
import re,sys
w=Path(sys.argv[1]);d=w/'PathUAM'
pat=r'^#print axioms (\S+)[ \t]*$'
def write(p,s,t):
    assert re.findall(pat,s,re.M)==re.findall(pat,t,re.M)
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
    p.write_text(t)
p,=d.glob('Path*Q35Mixing.lean')
s=p.read_text()
needle='/-- The full q=35 positive Fourier construction yields physical UAM. -/'
assert s.count(needle)==1
lemma='''/-- Expose the same exact error budget used by uniform_thirty_four.
The grid transport consumes this witness without unfolding concrete sums. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem grid_error_budget :
    ∃ T : ℝ, 0<T ∧
      (∀ x : Target 17, T*pathTarget 17 x=freeTrialCoeff 17 (code x)) ∧
      (|trialCoeff 17 0-freeTrialCoeff 17 0|+
        2*∑ x : Target 17, |trialCoeff 17 (code x)-freeTrialCoeff 17 (code x)| <
        T-freeTrialCoeff 17 0) := by
  refine ⟨T,by norm_num [T],base_targets,?_⟩
  rw [exact_error,show freeTrialCoeff 17 0 = Z 17 from rfl,mass_Z]
  norm_num [T]

'''
write(p,s,s.replace(needle,lemma+needle))
p=d/'PathGridOddCertificates.lean'
s=p.read_text()
i=s.index('theorem odd_grid_q35')
j=s.index('\nend PathUAM.GridPathReadout',i)
t=s[:i]+'''theorem odd_grid_q35 (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0) :
    UniformGridMixing 34 (17^2+1) t0 δ := by
  obtain ⟨T,hT,hbase,hgap⟩ := Q35.grid_error_budget
  exact odd_grid_of_error 17 (by decide) t0 δ hδ hd T hT hbase hgap
'''+s[j:]
write(p,s,t)
print('CP277 q35 budget witness transport; original exact certificate unchanged')
