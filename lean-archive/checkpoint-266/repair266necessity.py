from pathlib import Path
import re, sys
p = Path(sys.argv[1]) / 'PathUAM/PathNecessityFolded.lean'
s = p.read_text()
old = '      simp [hp,hD]\n    · simp [hp]'
new = '      have hcond : gapLow p.1 p.2 = a ∧ gapHigh p.1 p.2 = b := hp\n      simp only [hcond, if_true, hD] <;> ring\n    · simp only [hp, if_false, mul_zero]'
assert s.count(old) == 1
t = s.replace(old,new)
assert re.findall(r'^#print axioms (\S+)',s,re.M)==re.findall(r'^#print axioms (\S+)',t,re.M)
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
p.write_text(t)
