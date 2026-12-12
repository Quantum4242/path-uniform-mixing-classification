from pathlib import Path
import re,sys
w=Path(sys.argv[1]);p=w/'PathUAM'/'PathEvenEnvelopeBridge.lean'
s=p.read_text()
pat=r'(?m)^(\s*)simp \[asHist, hout\]$'
# The original uses an out-of-range list index, not a zero coefficient lookup.
def fix(m):
    ind=m.group(1)
    return ind+'simp only [asHist]\n'+ind+'rw [List.getElem?_eq_none (by omega)]\n'+ind+'rfl'
t,n=re.subn(pat,fix,s)
if n==0:
    pat=r'(?m)^(\s*)simp \[asHist,hout\]$'
    t,n=re.subn(pat,fix,s)
# Preserve each of the 44 explicit histogram cases.
assert n==44,(n,[l for l in s.splitlines() if 'hout' in l][:8])
anchor='theorem grouped_pattern_bound'
assert t.count(anchor)==1
t=t.replace(anchor,'set_option maxHeartbeats 4000000 in\nset_option maxRecDepth 10000 in\n'+anchor)
assert re.findall(r'^#print axioms .+$',s,re.M)==re.findall(r'^#print axioms .+$',t,re.M)
p.write_text(t)
print('PASS',n,'histogram out-of-range repairs; grouped bound budget increased')
