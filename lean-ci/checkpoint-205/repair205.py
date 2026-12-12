from pathlib import Path
import sys,re
p=Path(sys.argv[1])/'PathUAM'/'PathEvenCentral35PhysicalCount.lean'
s=p.read_text()
a='''    have H' := anti_stat B hw hz h0 ha f hf
    change (∑ i,f (B i).natAbs)=_ at H
    omega'''
b='''    have H' := anti_stat B hw hz h0 ha f hf
    change (∑ i : Fin 35,f (B i).natAbs)=2*(∑ i : Fin m,f (c i).natAbs) at H
    have he : 2*(∑ i : Fin m,f (c i).natAbs)=
        2*(∑ i : Fin 17,f (antiVec (axes B) i).natAbs) := H.symm.trans H'
    omega'''
assert s.count(a)==1
t=s.replace(a,b)
assert re.findall(r'^#print axioms .+$',s,re.M)==re.findall(r'^#print axioms .+$',t,re.M)
p.write_text(t)
print('PASS explicit transitivity of doubled anti statistics')
