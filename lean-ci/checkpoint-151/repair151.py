#!/usr/bin/env python3
from pathlib import Path
import hashlib,re,sys
w=Path(sys.argv[1]); src=w/'PathUAM'; base=Path(sys.argv[2]); frozen=set(re.findall(r'^import PathUAM\.(\w+)\s*$',base.read_text(encoding='utf-8-sig'),re.M)); assert len(frozen)==75
changes={}
def edit(suffix,digest,edits):
    files=list(src.glob('*'+suffix+'.lean')); assert len(files)==1,suffix
    p=files[0]; assert p.stem not in frozen
    raw=p.read_bytes(); assert hashlib.sha256(raw).hexdigest()==digest,p.name
    s=raw.decode(); t=s
    for a,b,k in edits:
        assert t.count(a)==k,(p.name,a,t.count(a)); t=t.replace(a,b)
    for rx in (r'^import .+$',r'^#print axioms .+$'):
        assert re.findall(rx,s,re.M)==re.findall(rx,t,re.M),p.name
    clean=re.sub(r'/-(?:(?!-/).)*-/|--[^\n]*','',t,flags=re.S)
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',clean,re.M)
    changes[p]=t
edit('EvenPolynomialRead','2c5cc0f07807a64c67b77ac8517d070eb941f072b03fd20b948b01c58c2e629f',[
('    rw [Int.cast_sum]\n    unfold counts\n    apply Finset.sum_congr rfl\n    intro i _\n    split <;> simp_all [indicator]\n  by_cases hk : k=0 <;> simp [realHist,deviation,hk,Int.cast_sub,he]', '''    push_cast
    unfold counts
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : (v i).natAbs=k <;> simp [indicator,h]
  simp only [realHist,deviation,Int.cast_sub,he]
  by_cases hk : k=0 <;> simp [hk]''',1),
('add_le_add_left (mul_le_mul_of_nonneg_left ih hx) _','add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ih hx)',1)])
edit('EvenPatternSymmetry','1d1bdceb13e3b33a070d0dbdcb2ed4d6fd4500aa55cf0bd0dc89b890c0bf804d',[
('e.sum_comp (fun','Equiv.sum_comp e (fun',2)])
edit('EvenShiftMultiplicity','598e8916b0f6187f8346673b7926ed077696b3148ab537eea417bb8be0ba234a',[
('if i<j then','if i < j then',5),('if j<i then','if j < i then',3),('by_cases h : i<j','by_cases h : i < j',1)])
edit('TripleChoiceBridge','16d0336c1c9f5e8ec7ba617e3571a9ad16be42c2823b8b2b25e3496da9b51f76',[
('induction b generalizing u f with','induction b generalizing f with',1)])
edit('EvenLargeCenter','55594c7e49e5556875cc3e37f8394cc047a5cd7106640beab862251576eb14ec',[
('  have htne : T.Nonempty := Finset.card_pos.mp (by omega)','  have htne : T.Nonempty := Finset.card_pos.mp (show 0<T.card by rw [htcard]; decide)',1)])
for p,t in changes.items():
    p.write_text(t); print('REPAIR',p.name)
print('PASS five source-hash guarded repairs; imports and named audit targets unchanged')
