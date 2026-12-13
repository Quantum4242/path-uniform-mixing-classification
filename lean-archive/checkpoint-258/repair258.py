#!/usr/bin/env python3
"""CP258 fix actual CP253 cast equality timeout: keep the lookup key intact."""
from pathlib import Path
import re,sys
p=Path(sys.argv[1])/'PathUAM/PathEvenFiniteLookup.lean'
s=p.read_text()
a='''  have he := scaledCoeff_exact b v hn
  have hf := numerator_cast n b 8 (liftKey (key v))
  rw [liftKey_exact v hw,cast_counts] at hf
  rw [numerator_exact b v 8 hn (fun i => (coordinate_le_weight v i).trans hw)] at hf
  have hc : (scaledCoeff b v : ℝ) =
      (iNumerator n b 8 (liftKey (key v)) : ℝ) := he.trans hf.symm
  exact (Int.cast_injective (α := ℝ)) hc'''
b='''  apply Int.cast_injective (α := ℝ)
  calc
    (scaledCoeff b v : ℝ) = EvenBudget.den (n:ℝ)*trialRead b freeHit v :=
      scaledCoeff_exact b v hn
    _ = numerator n b 8 (counts v) :=
      (numerator_exact b v 8 hn (fun i => (coordinate_le_weight v i).trans hw)).symm
    _ = numerator n b 8 (asReal (liftKey (key v))) := by
      rw [liftKey_exact v hw,cast_counts]
    _ = (iNumerator n b 8 (liftKey (key v)) : ℝ) :=
      (numerator_cast n b 8 (liftKey (key v))).symm'''
assert s.count(a)==1
t=s.replace(a,b)
assert re.findall(r'^#print axioms (\S+)',s,re.M)==re.findall(r'^#print axioms (\S+)',t,re.M)
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
p.write_text(t)
print('CP258 preserved both sides of cast equality using explicit intermediate histograms')
