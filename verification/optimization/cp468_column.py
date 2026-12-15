"""Build two matched column-only benchmark sources; never edit the frozen project."""
import ast, hashlib, json, re, sys
from pathlib import Path
w,out=map(Path,sys.argv[1:3]);p=w/'PathUAM/PathEvenFiniteCases3Q130B1.lean';s=p.read_text()
assert hashlib.sha256(p.read_bytes()).hexdigest()=='f30a07313be5e5459d7905c79905f4d0c0674c6bbe4d168198faf4191fe50c1d'
# Retain exact imported definitions M and Q (including every private quotient).
pre=s[:s.index('def free :')]
quot=s[s.index('set_option maxHeartbeats 0 in\nprivate def quotientCol0'):s.index('def decode :')]
col=s[s.index('set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem column_certificate'):s.index('theorem frequency_kernel')]
assert col.count('theorem column_certificate')==1 and col.count('norm_num [M,Q,')==1
M=ast.literal_eval(re.search(r'^def M\s*:[^\n]+? := (!\[.*?)(?=^\S|\Z)',pre,re.M|re.S)[1].replace('!','').strip())
assert len(M)==96 and all(len(row)==32 for row in M)
rows=[[i for i,row in enumerate(M) if row[j]] for j in range(32)]
assert sum(map(len,rows))==276
sup='!['+','.join('{'+','.join(map(str,row))+'}' if row else '∅' for row in rows)+']'
bridge='''
set_option maxRecDepth 100000 in
private def cp468Support : Fin 32 → Finset (Fin 96) := SUPPORT

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cp468_support : ∀ j i, i ∉ cp468Support j → M i j = 0 := by
  decide +kernel

theorem cp468_column_sum (j : Fin 32) :
    (∑ i : Fin 96, C (M i j : ℚ) * X^i.val) =
    ∑ i ∈ cp468Support j, C (M i j : ℚ) * X^i.val := by
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  simp [cp468_support j i hi]

'''.replace('SUPPORT',sup)
new=col.replace('  change Fin 32 at j\n','  change Fin 32 at j\n  rw [cp468_column_sum j]\n').replace('norm_num [M,Q,','norm_num [cp468Support,Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty,M,Q,')
assert new.split(' := by')[0]==col.split(' := by')[0]
ns='PathUAM.EvenFinitePrune.Concrete.q130_b1'
end='\nend q130_b1\nend PathUAM.EvenFinitePrune.Concrete\n'
out.mkdir(parents=True,exist_ok=True)
for mode,body,targets in [('Dense',col,['column_certificate']),('Sparse',bridge+new,['cp468_support','cp468_column_sum','column_certificate'])]:
    text=pre+quot+body+end+''.join('#print axioms '+ns+'.'+t+'\n' for t in targets)
    assert 'theorem row_certificate' not in text and 'theorem basis_certificate' not in text
    (out/('CP468'+mode+'.lean')).write_text(text)
(out/'benchmark.json').write_text(json.dumps({'sector':'q130_b1','dense_column_entries':3072,'nonzero_column_entries':276,'scope':'exact original column_certificate only; same M/Q definitions and original imports; support correctness included in sparse run'},indent=2)+'\n')
print('CP468 PREPARED',len(rows),sum(map(len,rows)))
