#!/usr/bin/env python3
"""CP233: remove the speculative correction_gap call using the actual
certified base_cost theorem and an explicit triangle-inequality proof.
Apply after CP229; the public statement and audit targets are unchanged.
Also parenthesize finite-gap sums and give the literal-list certificates
the same reduction budget as their surrounding concrete checks.
"""
from pathlib import Path
import re,sys
w=Path(sys.argv[1])/'PathUAM'
def edit(name,pairs):
    p=w/(name+'.lean');s=p.read_text();old=s
    for a,b,n in pairs:
        assert s.count(a)==n,(name,a,s.count(a),n)
        s=s.replace(a,b)
    assert re.findall(r'^#print axioms (\S+)',s,re.M)==re.findall(r'^#print axioms (\S+)',old,re.M)
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',s,re.M)
    p.write_text(s);print('PATCH',name)

edit('PathEvenSmallBudget',[
    ('''  have h := error_le_pattern_counts a b hn classify C hpattern hcount
  exact EvenCorrection.correction_gap b n N hN (expectation a) (trial a b)
    (fun x => mode a (EvenMarks.code x)) _ h hslack''',
     '''  classical
  let T := EvenCorrection.normalizer b n N
  let L := expectation a
  let F := trial a b
  let y := EvenCorrection.target b n N
  let M := fun x : EvenCorrection.Mark n => L (F * mode a (EvenMarks.code x))
  let I := EvenCorrection.independent b n
  have h := error_le_pattern_counts a b hn classify C hpattern hcount
  change |L F-EvenBudget.Z b n| +
    2*(∑ x : EvenCorrection.Mark n, |M x-I x|) ≤ _ at h
  have hm : L F-EvenBudget.Z b n ≤ |L F-EvenBudget.Z b n| := le_abs_self _
  have hx (x : EvenCorrection.Mark n) :
      |T*y x-M x| ≤ |T*y x-I x|+|M x-I x| := by
    calc
      _ = |(T*y x-I x)+(I x-M x)| := by congr 1 <;> ring
      _ ≤ |T*y x-I x|+|I x-M x| := abs_add_le _ _
      _ = _ := by rw [abs_sub_comm (I x) (M x)]
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => hx x)
  rw [Finset.sum_add_distrib] at hs
  have hb : (∑ x : EvenCorrection.Mark n, |T*y x-I x|) =
      (n:ℝ)*(|EvenBudget.U b n-EvenBudget.D b n|+
        |EvenBudget.bias b*EvenBudget.U b n-EvenBudget.W b n|) :=
    EvenCorrection.base_cost b n N (ne_of_gt hN)
  rw [hb] at hs
  change (∑ p : Fin 7,(C p:ℝ)*patternCost n b p) <
    T-EvenBudget.Z b n-2*n*(|EvenBudget.U b n-EvenBudget.D b n|+
      |EvenBudget.bias b*EvenBudget.U b n-EvenBudget.W b n|) at hslack
  change 2*(∑ x : EvenCorrection.Mark n, |T*y x-M x|)<T-L F
  linarith only [h,hm,hs,hslack]''',1),
    ('''    2*∑ x : EvenCorrection.Mark n,
      |EvenCorrection.normalizer b n N*EvenCorrection.target b n N x-
        expectation a (trial a b*mode a (EvenMarks.code x))|
      <''','''    2*(∑ x : EvenCorrection.Mark n,
      |EvenCorrection.normalizer b n N*EvenCorrection.target b n N x-
        expectation a (trial a b*mode a (EvenMarks.code x))|)
      <''',1)])
edit('PathEvenFiniteGap',[
    ('''    2*∑ x : EvenCorrection.Mark n,
      |T*EvenCorrection.target b n N x-finiteRead b R (EvenMarks.code x)|''',
     '''    2*(∑ x : EvenCorrection.Mark n,
      |T*EvenCorrection.target b n N x-finiteRead b R (EvenMarks.code x)|)''',1)])
edit('PathEvenFiniteInteger',[
    ('''    2*∑ x : EvenCorrection.Mark n, |targetInteger b u x-scaledMoment b R (EvenMarks.code x)|''',
     '''    2*(∑ x : EvenCorrection.Mark n, |targetInteger b u x-scaledMoment b R (EvenMarks.code x)|)''',1)])
# All four generated gap modules have one literalR per sector.
for p in sorted(w.glob('PathEvenFiniteGapCases*.lean')):
    s=p.read_text();old=s
    assert s.count('private def literalR :') in (4,6,8)
    s=s.replace('private def literalR :','set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nprivate def literalR :')
    assert re.findall(r'^#print axioms (\S+)',s,re.M)==re.findall(r'^#print axioms (\S+)',old,re.M)
    p.write_text(s);print('PATCH',p.name)
print('PASS CP233 static correction bridge and gap reduction guards; no new public targets')
