from pathlib import Path
import re,sys
p=Path(sys.argv[1])/'PathUAM'/'PathEvenActualInventory.lean'
s=p.read_text()
t=s
for j,w,k,p0,A in [(0,5,5,5,1),(1,7,7,7,1),(3,10,5,5,2)]:
    a=f'    exact ⟨Prod.ext (by simpa using H.1) H.2,single_cap U c {p0} {A} h⟩'
    b=f'''    refine ⟨?_,single_cap U c {p0} {A} h⟩
    change physicalSignature c=({w},{k})
    apply Prod.ext
    · change OddMoments.weight c={w}
      exact H.1
    · exact H.2'''
    assert t.count(a)==1
    t=t.replace(a,b)
assert re.findall(r'^#print axioms .+$',s,re.M)==re.findall(r'^#print axioms .+$',t,re.M)
p.write_text(t)
print('PASS explicit weight and occupancy for three pure branches')
