from pathlib import Path
import sys,re
p=Path(sys.argv[1])/'PathUAM'/'PathEvenCentral35Stat.lean'
s=p.read_text()
a='  simp_rw [hadd,congrFun hrow,congrFun hcol]'
assert s.count(a)==2
b='''  have hsum : (∑ i : Fin 5,∑ j : Fin 7,f (A i j).natAbs)=
      ∑ i : Fin 5,∑ j : Fin 7,f (((fun i => A i 0) i)+((fun j => A 0 j) j)).natAbs := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun z : ℤ => f z.natAbs) (hadd i j)
  rw [hsum,hrow,hcol]'''
t=s.replace(a,b)
assert re.findall(r'^#print axioms .+$',s,re.M)==re.findall(r'^#print axioms .+$',t,re.M)
p.write_text(t)
print('PASS nonrecursive pointwise central coefficient substitution')
