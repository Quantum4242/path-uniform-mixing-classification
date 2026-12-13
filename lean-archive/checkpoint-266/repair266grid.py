from pathlib import Path
import re, sys
p = Path(sys.argv[1]) / 'PathUAM/PathGridFullSupport.lean'
s = p.read_text()
t = s
for old,new in [
    ('ENNReal.toReal_ofReal hp z','ENNReal.toReal_ofReal (hp z)'),
    ('Circle.continuous_exp.comp','Circle.exp.continuous.comp'),
    ('0<|c|+1','0 < |c| + 1'),
    ('s≤Real.pi/(|c|+1)','s ≤ Real.pi / (|c| + 1)'),
    ('Real.pi/(|c|+1)','Real.pi / (|c| + 1)'),
    ('|s*c|<2*Real.pi','|s*c| < 2*Real.pi')
]:
    assert t.count(old)==1,old
    t=t.replace(old,new)
assert re.findall(r'^#print axioms (\S+)',s,re.M)==re.findall(r'^#print axioms (\S+)',t,re.M)
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
p.write_text(t)
