#!/usr/bin/env python3
from pathlib import Path
import re,sys
d=Path(sys.argv[1])/'PathUAM'
def patch(name, pairs):
    p=d/(name+'.lean')
    s=p.read_text(); t=s
    for old,new in pairs:
        assert t.count(old)==1,(name,old)
        t=t.replace(old,new)
    assert re.findall(r'^#print axioms (\S+)',s,re.M)==re.findall(r'^#print axioms (\S+)',t,re.M)
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
    p.write_text(t)
    print('CP273 repaired', name)
if sys.argv[2] in ('even','all'):
    patch('PathGridEvenTransport', [('fun e => h (Fin.ext (congrArg Fin.val e))','fun e => h (Fin.ext (congrArg (fun x : Fin (2*m+1) => x.val) e))')])
if sys.argv[2] in ('odd','all'):
    patch('PathGridOddCertificates', [
        ('theorem odd_grid_q25', '''attribute [local irreducible] OddMoments.trialCoeff OddMoments.code OddMoments.pathTarget LargePrimeGap.freeTrialCoeff

private theorem margin_pos (a b : ℝ) (h : a-b=677539/576) : b<a := by linarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem odd_grid_q25'''),
        ('  have h := Q25.exact_margin\n  linarith','''  exact margin_pos _ _ Q25.exact_margin'''),
        ('theorem odd_grid_q35', '''set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem odd_grid_q35'''),
        ('  apply odd_grid_of_error 17 (by decide) t0 δ hδ hd\n    (normalizer 17) (normalizer_pos 17 (by decide))\n    (normalizer_targets 17 (by decide))\n  rw [Q35.exact_error]\n  exact (show (31239432:ℝ)/83521 < 696 by norm_num).trans\n    (normalizer_slack 17 (by decide))', '''  have hm : 3≤(17:ℕ) := by decide
  have h3 : ¬3∣2*17+1 := by decide
  refine odd_grid_of_error 17 h3 t0 δ hδ hd
    (normalizer 17) (normalizer_pos 17 hm)
    (normalizer_targets 17 hm) ?_
  exact lt_of_eq_of_lt Q35.exact_error
    ((show (31239432:ℝ)/83521 < 696 by norm_num).trans (normalizer_slack 17 hm))''')])
