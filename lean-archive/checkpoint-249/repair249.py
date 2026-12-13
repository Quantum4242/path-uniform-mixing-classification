#!/usr/bin/env python3
"""CP249 repair the two actual CP248 character algebra errors."""
from pathlib import Path
import re,sys
p=Path(sys.argv[1])/'PathUAM/PathGridCharacters.lean'
s=p.read_text()
pairs=[
('  continuous_toFun := by unfold Phase.char; fun_prop',
'''  continuous_toFun := by
    have hc : Continuous (Phase.char v) := by unfold Phase.char; fun_prop
    exact continuous_subtype_val.comp (hc.comp continuous_subtype_val)'''),
('''  simp [monomial, Phase.char, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib,
    Circle.coe_inv_eq_conj, ContinuousMap.star_apply]''',
'''  have h : Phase.char (-v) z.val = (Phase.char v z.val)⁻¹ := by
    simp [Phase.char, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib]
  change (Phase.char (-v) z.val : ℂ) = star (Phase.char v z.val : ℂ)
  rw [h, Circle.coe_inv_eq_conj] <;> rfl''')]
t=s
for a,b in pairs:
    assert t.count(a)==1
    t=t.replace(a,b)
assert re.findall(r'^#print axioms (\S+)',s,re.M)==re.findall(r'^#print axioms (\S+)',t,re.M)
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
p.write_text(t)
print('CP249 character continuity and inversion repaired')
