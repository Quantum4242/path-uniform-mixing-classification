#!/usr/bin/env python3
from pathlib import Path
import hashlib,re,sys
w=Path(sys.argv[1]); src=w/'PathUAM'; base=Path(sys.argv[2]); frozen=set(re.findall(r'^import PathUAM\.(\w+)\s*$',base.read_text(encoding='utf-8-sig'),re.M)); assert len(frozen)==75
changes={}
def edit(suffix,digest,edits):
    fs=list(src.glob('*'+suffix+'.lean')); assert len(fs)==1,suffix
    p=fs[0]; assert p.stem not in frozen
    raw=p.read_bytes(); assert hashlib.sha256(raw).hexdigest()==digest,p.name
    s=raw.decode(); t=s
    for a,b,k in edits:
        assert t.count(a)==k,(p.name,a,t.count(a)); t=t.replace(a,b)
    for rx in (r'^import .+$',r'^#print axioms .+$'):
        assert re.findall(rx,s,re.M)==re.findall(rx,t,re.M),p.name
    clean=re.sub(r'/-(?:(?!-/).)*-/|--[^\n]*','',t,flags=re.S)
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',clean,re.M)
    changes[p]=t
edit('EvenCenterGeometry','6939ae3773bf1285d016309809c6429e78e6cff57949d97ea4539288019dbec1',[
('  have hcard := Finset.card_erase_of_mem hi','  have hcard : (S.erase i).card=S.card-1 := Finset.card_erase_of_mem (show i∈S from hi)',1),
('  change S.card=20 at hs\n  have hp', '  change S.card=20 at hs\n  have h19 : (S.erase i).card=19 := by rw [hcard,hs]\n  rw [h19] at hrest\n  have hp',1)])
edit('EvenMarks','facf54a8a684c3ee03b435745d4f3c3d4e8a049b114a0abd318b2d0c08d5be50',[
('by rw [weight_unit,weight_unit]','by simp only [weight_unit] <;> decide',3),
('    rw [Phase.haar_gram,if_neg (freq_sum_ne_zero m h3 x y),freq_sub_zero m h3 x y]\n    split_ifs <;> norm_num','''    rw [Phase.haar_gram]
    by_cases h : x=y
    · have hf := (freq_sub_zero m h3 x y).2 h
      simp [freq_sum_ne_zero m h3 x y,hf,h]
    · have hf : Phase.freq (EvenParity.energy m) (code x-code y)≠0 := fun e => h ((freq_sub_zero m h3 x y).1 e)
      simp [freq_sum_ne_zero m h3 x y,hf,h]''',1)])
edit('TripleModelOccupancy','bf022577eb45d1e5e84b5b8daa96ad26fe90815e5c66dc52792014752ab04789',[
('((3*b+1:ℝ)⁻¹)','((((3*b+1:ℕ):ℝ))⁻¹)',5),
('    10000*((3*b+1:ℕ):ℤ)^4','    (10000*((3*b+1:ℕ):ℤ)^4',1),
('    49*(FastOccupancy.fastWays (List.ofFn (v-c)) 4 4:ℤ)','    49*(FastOccupancy.fastWays (List.ofFn (v-c)) 4 4:ℤ))',1),
('  push_cast\n  simp only [FastOccupancy.fastWays_eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]\n  have hm : (3*(b:ℝ)+1)≠0 := by positivity\n  field_simp [hm] <;> ring','''  simp only [Int.cast_sum,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast,
    FastOccupancy.fastWays_eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  have hm : ((3*b+1:ℕ):ℝ)≠0 := by positivity
  field_simp [hm] <;> ring''',1),
('    simp [hz] at h\n    omega','    simp [hz] at h',1),
('(∑ i : Fin b, (P i:ℤ)-(N i:ℤ))','(∑ i : Fin b, ((P i:ℤ)-(N i:ℤ)))',1),
('  simp only [unit,Pi.sub_apply] at ha hc','''  change (if a=a then (1:ℤ) else 0)-(if a=c then 1 else 0) =
    (if a=d then 1 else 0)-(if a=e then 1 else 0) at ha
  change (if c=a then (1:ℤ) else 0)-(if c=c then 1 else 0) =
    (if c=d then 1 else 0)-(if c=e then 1 else 0) at hc''',1)])
edit('TripleErrorBudget','3ec3107e73429aecccbcf8bc12ecd6fd3ddbc8c5e7b0edb5614d67c690a8f4a4',[
('open TriplePhaseModel ClassCosts','open TriplePhaseModel ClassCosts LargePrimeGap',1),
('    exact ⟨by omega,q,by omega,by omega⟩','    exact ⟨by omega,q,by omega,by first | omega | simpa using d⟩',3),
('0<m','0 < m',3),
('  · simp [tenSimple,hc,h.1,h.2.2.2]','  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hc,h.1,h.2.2.2⟩))))',1)])
for p,t in changes.items():
    p.write_text(t); print('REPAIR',p.name)
print('PASS four byte-guarded replacements; imports and audit names preserved')
