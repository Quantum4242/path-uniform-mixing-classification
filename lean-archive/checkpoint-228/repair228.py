#!/usr/bin/env python3
"""CP228 actual CP225/CP222 repairs, after CP227 generated overlay."""
from pathlib import Path
import re,sys
w=Path(sys.argv[1])/'PathUAM'
def edit(name,pairs):
    p,=w.glob(name+'.lean'); s=p.read_text(); old=s
    for a,b,n in pairs:
        assert s.count(a)==n,(p.name,a,s.count(a),n)
        s=s.replace(a,b)
    assert s!=old
    assert re.findall(r'^#print axioms (\S+)',s,re.M)==re.findall(r'^#print axioms (\S+)',old,re.M)
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',s,re.M)
    p.write_text(s); print('PATCH',p.name)

# The subtraction must remain inside the summation binder.
edit('PathEvenFinitePrune',[
    ('∑ i, (prefixSum i).natAbs-B*M i','∑ i, ((prefixSum i).natAbs-B*M i)',2)])
edit('PathEvenFiniteSearch',[
    ('∑ i,(P i).natAbs-B*maxColumn A i','∑ i,((P i).natAbs-B*maxColumn A i)',1)])
# Explicit ofReal prevents elaboration of a complex-valued Bochner integral.
edit('PathEvenWeightedMoments',[
    ('((∫ z, f z*Phase.cosine a u z ∂Phase.law a):ℂ)',
     'Complex.ofReal (∫ z, f z*Phase.cosine a u z ∂Phase.law a)',1)])
# Use the actual source from CP225, not the older compressed archive.
edit('PathEvenSymTransport',[
    ('  unfold CentralMixedTransport.halfStat\n  omega',
     '''  change 2*CentralMixedTransport.halfStat
    (fun i => D (OddCyclicLift.idx r (i,false)) 0)
    (fun j => D 0 (OddCyclicLift.idx s (j,false))) (fun z => F z.natAbs) =
      2*(∑ i, F (c i).natAbs) at hstat
  exact (mul_left_cancel₀ (by norm_num : (2:ℤ)≠0) hstat).symm''',1),
    ('0<|A|','0 < |A|',1),
    ('=|z|*F 1','= |z| * F 1',1),
    ('=|a i|*F 1','= |a i| * F 1',1),
    ('=|b j|*F 1','= |b j| * F 1',1),
    ('=|a i+b j|*F 1','= |a i+b j| * F 1',1)])
edit('*TripleQ39',[
    ('open LargePrimeGap FreeMoments GeneralOddBudget FastOccupancy TripleFactorization',
     'open LargePrimeGap FreeMoments GeneralOddBudget FastOccupancy TripleFactorization\nset_option maxRecDepth 100000\nset_option maxHeartbeats 20000000',1),
    ('simp [center,ComponentDecomposition.component,ComponentDecomposition.fold]',
     'simp [center,ComponentDecomposition.component,ComponentDecomposition.fold,Nat.mod_one]',1),
    ('simp [outside,ComponentDecomposition.fold]',
     'simp [outside,ComponentDecomposition.fold,Nat.mod_one]',1),
    ('intro j hj; simp','intro j hj; simp [Nat.mod_one]',1),
    ('(normalizer 6) (normalizer_pos 6 (by decide))',
     '(TripleFinalBudget.normalizer 6) (TripleFinalBudget.normalizer_pos 6 (by decide))',1),
    ('have hs : normalizer 6-mass 6-baseError 6=','have hs : TripleFinalBudget.normalizer 6-TripleFinalBudget.mass 6-baseError 6=',1)])
# Degree_lower takes the primitive root implicitly, as checked in the frozen source.
edit('PathEvenFiniteKernel',[
    ('CyclotomicKernel.degree_lower N hN hz P hn he','CyclotomicKernel.degree_lower N hN hz P hn he',1),
    ('(hD : D≤N.totient) (z : ℂ)', '(hD : D≤N.totient) (z : ℂ)',1),
    ('by exact_mod_cast hD','by exact_mod_cast hD',1)]) if False else None
print('CP228: unchanged audit inventory.')
