#!/usr/bin/env python3
"""CP262 replace nonmatching root-power simp with explicit real-part identity."""
from pathlib import Path
import re,sys
p=Path(sys.argv[1])/'PathUAM/PathNecessityOddCollision.lean';s=p.read_text()
for n in [5,7]:
    a=f'''  have h := congrArg Complex.re (hw.geom_sum_eq_zero (by decide))
  simp only [Finset.sum_range_succ, pow_zero,Complex.add_re,Complex.one_re,Complex.zero_re] at h
  dsimp only [w] at h
  simp only [root_re] at h
  norm_num at h'''
    b=f'''  have hre (j : ℕ) : (w^j).re = Real.cos ((2*Real.pi/({n}:ℝ))*(j:ℝ)) :=
    root_re {n} j
  have hs : (∑ j ∈ Finset.range {n}, w^j) = 0 := hw.geom_sum_eq_zero (by decide)
  have h : (∑ j ∈ Finset.range {n}, (w^j).re) = 0 := by
    have hsum (l : ℕ) : (∑ j ∈ Finset.range l, w^j).re =
        ∑ j ∈ Finset.range l, (w^j).re := by
      induction l with
      | zero => simp
      | succ l ih => simp only [Finset.sum_range_succ,Complex.add_re,ih]
    rw [← hsum,hs,Complex.zero_re]
  simp only [hre] at h
  norm_num [Finset.sum_range_succ] at h'''
    assert a in s
    s=s.replace(a,b,1)
assert len(re.findall(r'^#print axioms ',s,re.M))==4
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',s,re.M)
p.write_text(s)
print('CP262 explicit local root real-part rewrite')
