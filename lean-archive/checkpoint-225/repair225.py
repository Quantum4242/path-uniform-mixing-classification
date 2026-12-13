#!/usr/bin/env python3
"""CP225: targeted fixes from actual CP222 and CP224 diagnostics.
Apply after merge224. Preserve all existing audit targets.
The older SymTransport/Q39 modules need effective source inspection;
their exact windows are emitted by the next audit, not guessed here.
"""
from pathlib import Path
import re,sys
w=Path(sys.argv[1])/'PathUAM'
def edit(name, changes):
    p,=w.glob(name+'.lean'); s=p.read_text(); old=s
    for a,b,n in changes:
        assert s.count(a)==n,(p.name,a,s.count(a),n)
        s=s.replace(a,b)
    assert s!=old
    assert re.findall(r'^#print axioms (\S+)',s,re.M)==re.findall(r'^#print axioms (\S+)',old,re.M)
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',s,re.M)
    p.write_text(s)
    print('PATCH',p.name)

edit('PathEvenWeightedMoments',[
    ('''  simp [Phase.cosine,character_inv,Circle.coe_inv_eq_conj]''',
     '''  change (Phase.char u (z⁻¹).val:ℂ).re=(Phase.char u z.val:ℂ).re
  rw [character_inv a u z,Circle.coe_inv_eq_conj]
  simp''',1),
    ('''  unfold weightedChar
  rw [← integral_re hi]
  simp [Phase.cosine,Complex.mul_re]''',
     '''  unfold weightedChar
  calc
    _ = ∫ z : Phase.group a, RCLike.re ((f z:ℂ)*(Phase.char u z.val:ℂ)) ∂Phase.law a :=
      (integral_re hi).symm
    _ = _ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro z
      change ((f z:ℂ)*(Phase.char u z.val:ℂ)).re=_
      simp [Phase.cosine,Complex.mul_re]''',1),
    ('''    funext z
    simp [F,hf,character_inv,Circle.coe_inv_eq_conj]''',
     '''    funext z
    change (f z⁻¹:ℂ)*(Phase.char u (z⁻¹).val:ℂ)=
      star ((f z:ℂ)*(Phase.char u z.val:ℂ))
    rw [hf z,character_inv a u z,Circle.coe_inv_eq_conj]
    simp [Complex.star_def]''',1),
    ('''  · simpa using weightedChar_re a f hc u
  · simpa using weightedChar_im_zero a f hs u''',
     '''  · rw [Complex.ofReal_re]
    exact weightedChar_re a f hc u
  · rw [Complex.ofReal_im]
    exact weightedChar_im_zero a f hs u''',1),
    ('''  intro z
  rw [character_add,extend_character,extend_character]''',
     '''  intro z
  dsimp only
  rw [character_add,extend_character,extend_character]''',1),
    ('''  simp [Complex.mul_re]

/-- A zero singleton''',
     '''  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

/-- A zero singleton''',1)])

# The pilot ran and certified all five parsed declarations. The other
# two were not parsed because 'partial' is a reserved Lean keyword.
p=w/'PathEvenFinitePrune.lean'; s=p.read_text()
t=re.sub(r'\bpartial\b','prefixSum',s)
assert t!=s
assert re.findall(r'^#print axioms (\S+)',s,re.M)==re.findall(r'^#print axioms (\S+)',t,re.M)
p.write_text(t)
print('PATCH',p.name)

# Ambiguous real spectrum and signed scalar multiplication.
p=w/'PathEven385Closure.lean'; s=p.read_text()
assert s.count('Phase.freq (energy m)')==2
t=s.replace('Phase.freq (energy m)','Phase.freq (EvenParity.energy m)')
# exact failure was the hanti argument to Cyclic385.exclude_block
pat=r'(Cyclic385\.exclude_block[\s\S]*?\bh0\s+)hanti\b'
t,num=re.subn(pat,r'\1(by intro i; simpa only [neg_one_mul] using hanti i)',t)
assert num==1
assert re.findall(r'^#print axioms (\S+)',s,re.M)==re.findall(r'^#print axioms (\S+)',t,re.M)
p.write_text(t);print('PATCH',p.name)

# Unambiguous finite pilot statement, avoid changing type of a dependent binder.
# Keep source as generated until the compiler reaches it.
print('CP225: three targeted repairs, unchanged audit inventory.')
