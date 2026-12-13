#!/usr/bin/env python3
"""CP254 fix actual CP252 density-integral rewrite mismatch."""
from pathlib import Path
import re,sys
p=Path(sys.argv[1])/'PathUAM/PathGridWeighted.lean'
s=p.read_text()
a='''  rw [integral_withDensity_eq_integral_toReal_smul
    (ENNReal.continuous_ofReal.comp ρ.continuous).measurable
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f]'''
b='''  have hmeas : Measurable (fun z : Phase.group a => ENNReal.ofReal (ρ z)) :=
    (ENNReal.continuous_ofReal.comp ρ.continuous).measurable
  have htop : ∀ᵐ z ∂Phase.law a, ENNReal.ofReal (ρ z) < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul (μ := Phase.law a) hmeas htop f]'''
assert s.count(a)==1
t=s.replace(a,b)
assert re.findall(r'^#print axioms (\S+)',s,re.M)==re.findall(r'^#print axioms (\S+)',t,re.M)
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
p.write_text(t)
print('CP254 explicit measurable density lambda installed')
