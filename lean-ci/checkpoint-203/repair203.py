from pathlib import Path
import sys,re
p=Path(sys.argv[1])/'PathUAM'/'PathEvenCentral35Stat.lean'
s=p.read_text()
a='  norm_num [symVec,Q35.fromAxes,Q35.lattice,Fin.sum_univ_succ,Fin.succ,hf] <;> omega'
b='''  clear_value x
  rcases x with ⟨a,b,c,d,e⟩
  norm_num [symVec,Q35.fromAxes,Q35.lattice,Fin.sum_univ_succ,Fin.succ,hf] <;> ring'''
assert s.count(a)==1
t=s.replace(a,b)
a='  norm_num [antiVec,Fin.sum_univ_succ,Fin.succ,hf,hneg2,hneg,Int.natAbs_neg,← sub_eq_add_neg] <;> omega'
b='''  have hneg3 (u v : ℤ) : (-u-v).natAbs=(u+v).natAbs := by
    rw [show -u-v=-(u+v) by ring,Int.natAbs_neg]
  clear_value x
  rcases x with ⟨a,b,c,d,e⟩
  norm_num [antiVec,Fin.sum_univ_succ,Fin.succ,hf,hneg2,hneg,Int.natAbs_neg,← sub_eq_add_neg] <;>
    simp only [hneg3,hneg,hneg2,Int.natAbs_neg] <;> ring'''
assert t.count(a)==1
t=t.replace(a,b)
assert re.findall(r'^#print axioms .+$',s,re.M)==re.findall(r'^#print axioms .+$',t,re.M)
p.write_text(t)
print('PASS explicit independent axes and negated sum normalization')
