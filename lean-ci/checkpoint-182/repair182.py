from pathlib import Path
import re,sys
w=Path(sys.argv[1])/'PathUAM'
p=w/'PathEvenActual385.lean'; s=p.read_text()
t=s.replace('theorem actual_385_excluded','set_option maxRecDepth 10000 in\ntheorem actual_385_excluded').replace('← EvenCosetTransport.coset_mass,hmass','← EvenCosetTransport.coset_mass m c g 385 t hn ht,hmass')
assert t!=s
assert re.findall(r'^#print axioms .+$',s,re.M)==re.findall(r'^#print axioms .+$',t,re.M)
p.write_text(t)
p=w/'PathEvenActualLargeCount.lean'; s=p.read_text()
a='have hcond : CentralMixed.Conductors r s := by\n    rcases hshape with h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> decide'
b=a.replace('<;> decide','<;> norm_num [CentralMixed.Conductors]')
assert s.count(a)==1
t=s.replace(a,b)
a='norm_num at hi <;> try (obtain ⟨ha,hb⟩ := hi\n      rw [ha,hb] at hw\n      norm_num [CentralMixed.baseline] at hw) <;> omega'
b='norm_num at hi <;> rcases hi with ⟨ha,hb⟩ <;>\n      rw [ha,hb] at hw <;> norm_num [CentralMixed.baseline] at hw <;> omega'
assert t.count(a)==6
t=t.replace(a,b)
assert re.findall(r'^#print axioms .+$',s,re.M)==re.findall(r'^#print axioms .+$',t,re.M)
p.write_text(t)
print('PASS actual 385 and six large-count repairs')
