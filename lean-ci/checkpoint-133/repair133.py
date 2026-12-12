#!/usr/bin/env python3
from pathlib import Path
import re, sys
w=Path(sys.argv[1]); base=Path(sys.argv[2]); src=w/'PathUAM'
frozen=set(re.findall(r'^import PathUAM\.(\w+)\s*$',base.read_text(encoding='utf-8-sig'),re.M)); assert len(frozen)==75
changed={}
def edit(suffix,pairs):
    fs=list(src.glob('*'+suffix+'.lean')); assert len(fs)==1,suffix
    p=fs[0]; assert p.stem not in frozen,p.name
    s=p.read_text(encoding='utf-8-sig'); t=s
    for a,b in pairs:
        assert t.count(a)==1,(p.name,a); t=t.replace(a,b)
    for rx in (r'^#print axioms .+$',r'^import .+$'):
        assert re.findall(rx,s,re.M)==re.findall(rx,t,re.M),p.name
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M),p.name
    changed[p]=t
line='        simpa only [lift_idx] using h _ _ he'
# Each occurrence has different preceding index geometry. Use explicit
# applications of the two already-certified lift_idx identities.
edit('TripleCoverage',[
('          simp [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_of_lt ha]\n'+line, '''          simp [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_of_lt ha]
        have H := h (idx m (coordinate b (.inr (r,1)),true))
          (idx m (coordinate b (.inr (r,0)),false)) he
        change lift m v (idx m (coordinate b (.inr (r,1)),true)) =
          lift m v (idx m (coordinate b (.inr (r,0)),false)) at H
        rw [OddCyclicLift.lift_idx,OddCyclicLift.lift_idx] at H
        exact H'''),
('          simp [Nat.add_mod,Nat.mod_eq_of_lt ha]\n'+line, '''          simp [Nat.add_mod,Nat.mod_eq_of_lt ha]
        have H := h (idx m (coordinate b (.inr (r,2)),false))
          (idx m (coordinate b (.inr (r,0)),false)) he
        change lift m v (idx m (coordinate b (.inr (r,2)),false)) =
          lift m v (idx m (coordinate b (.inr (r,0)),false)) at H
        rw [OddCyclicLift.lift_idx,OddCyclicLift.lift_idx] at H
        exact H'''),
('exact model_small_even_zero b v h hw he','exact model_small_even_zero v h hw he')])
# Apply the same cardinality repair in the blocked downstream module as well.
# Use a standalone typed equation, rather than rewriting the product under
# elaboration-dependent notation.
for mod,prefix in [('EvenProjective','support'),('EvenLargeCenter','he')]:
    edit(mod,[(f'  rw [{prefix},Finset.card_image_of_injOn (fun _ _ _ _ h => idx_injective m h),Finset.card_product]\n  simp <;> omega',f'''  rw [{prefix},Finset.card_image_of_injOn (fun _ _ _ _ h => idx_injective m h)]
  have hcard (S : Finset (Fin m)) :
      (S.product (Finset.univ : Finset Bool)).card = S.card * 2 := by
    calc
      _ = S.card * (Finset.univ : Finset Bool).card := by
        first | exact Finset.card_product _ _ | exact Finset.card_product | simp [Finset.card_product]
      _ = _ := by simp
  rw [hcard]
  omega''')])
for p,t in changed.items():
    p.write_text(t,encoding='utf-8'); print('REPAIR',p.name)
print('PASS guarded replacements; imports and named audit commands unchanged')
