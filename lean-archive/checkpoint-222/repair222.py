#!/usr/bin/env python3
"""CP222 batch repairs from CP218/CP215 actual compiler diagnostics.
Install after CP219, CP220 and CP221 overlays. Audit names unchanged.
"""
from pathlib import Path
import re,sys
w=Path(sys.argv[1])/'PathUAM'
def edit(name,pairs):
    p,=w.glob(name+'.lean')
    s=p.read_text(); old=s
    for a,b,n in pairs:
        assert s.count(a)==n,(p.name,a,s.count(a),n)
        s=s.replace(a,b)
    assert s!=old
    assert re.findall(r'^#print axioms (\S+)',s,re.M)==re.findall(r'^#print axioms (\S+)',old,re.M)
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',s,re.M)
    p.write_text(s)
    print('PATCH',p.name)

edit('PathEvenFourierAlgebra',[
    ('  intro z\n  rw [h z,k z]', '  intro z\n  dsimp only\n  rw [h z,k z]',2),
    ('  intro z\n  rw [h z]', '  intro z\n  dsimp only\n  rw [h z]',1),
    ('HasFourier a (fun z => ((K*(F z+L+∑ i,D i*Phase.cosine a (v i) z)):ℝ):ℂ)',
     'HasFourier a (fun z => Complex.ofReal (K*(F z+L+∑ i,D i*Phase.cosine a (v i) z)))',1)])
# Make the exact namespace of the actual density explicit. Mode evaluation is definitional.
edit('PathEvenPhysicalProduct',[
    ('open EvenGlobalCover EvenParity\n','open EvenGlobalCover EvenParity EvenGlobalBudget\n',1),
    ('    ContinuousMap.sum_apply,smul_eq_mul,mul_one] <;> rfl',
     '    ContinuousMap.sum_apply,smul_eq_mul,mul_one,EvenFourier.mode] <;> rfl',1)])
# The original private denominator is definitionally the same in both modules;
# exposing it allows the same already-certified simp proof as physical_difference.
edit('*TripleFinalBudget',[
    ('private def den (b : ℕ) : ℝ := ((3*b+1:ℕ):ℝ)^4',
     'def den (b : ℕ) : ℝ := ((3*b+1:ℕ):ℝ)^4',1)])
edit('*TripleTargetCounts',[
    ('[singleMoment,Nat.cast_add,Nat.cast_ofNat]',
     '[singleMoment,TripleFinalBudget.den,Nat.cast_add,Nat.cast_ofNat]',2),
    ('[withinMoment,Nat.cast_add,Nat.cast_ofNat]',
     '[withinMoment,TripleFinalBudget.den,Nat.cast_add,Nat.cast_ofNat]',1),
    ('[acrossMoment,Nat.cast_add,Nat.cast_ofNat]',
     '[acrossMoment,TripleFinalBudget.den,Nat.cast_add,Nat.cast_ofNat]',1),
    ('simp [FreeMoments.charge,code,unit,Pi.add_apply,Finset.sum_add_distrib] at hc',
     'simp [FreeMoments.charge,OddMoments.code,OddMoments.unit,Pi.add_apply,Finset.sum_add_distrib] at hc',1)])
# Parenthesize the full sum on the right of the mass identity and the
# individual conjuncts before constructing the witness. Avoid flattening
# angle brackets through an equality constructor.
edit('PathEvenSelectedTransport',[
    ('(∑ i, (B i).natAbs)=∑ j : Fin (modulus m), if j.val%g=r then (lift m c j).natAbs else 0 ∧',
     '((∑ i, (B i).natAbs)=(∑ j : Fin (modulus m), if j.val%g=r then (lift m c j).natAbs else 0)) ∧',1),
    ('''  refine ⟨B,S,centered_zero m c g h r hn hr hc,centered_anti m c g h r hn hr hc,
    centered_eval_zero m c g h r hn hr hz,centered_mass m c g h r hn hr,?_,minimal_unscale S F a ha hmin,?_⟩''',
     '''  refine ⟨B,S,?_⟩
  refine And.intro (centered_zero m c g h r hn hr hc) ?_
  refine And.intro (centered_anti m c g h r hn hr hc) ?_
  refine And.intro (centered_eval_zero m c g h r hn hr hz) ?_
  refine And.intro (centered_mass m c g h r hn hr) ?_
  refine And.intro ?_ (And.intro (minimal_unscale S F a ha hmin) ?_)''',1)])
print('CP222: unchanged audit inventory; candidate repairs only.')
