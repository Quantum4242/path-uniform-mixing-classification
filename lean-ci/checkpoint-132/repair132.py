#!/usr/bin/env python3
from pathlib import Path
import re, sys, hashlib
w=Path(sys.argv[1]); base=Path(sys.argv[2]); src=w/'PathUAM'
frozen=set(re.findall(r'^import PathUAM\.(\w+)\s*$',base.read_text(encoding='utf-8-sig'),re.M)); assert len(frozen)==75
changed={}
def edit(suffix,digest,pairs):
    fs=list(src.glob('*'+suffix+'.lean')); assert len(fs)==1,suffix
    p=fs[0]; assert p.stem not in frozen
    original=p.read_bytes(); assert hashlib.sha256(original).hexdigest()==digest,p.name
    s=original.decode('utf-8'); t=s
    for a,b in pairs:
        assert t.count(a)==1,(p.name,a); t=t.replace(a,b)
    for rx in (r'^#print axioms .+$',r'^import .+$'):
        assert re.findall(rx,s,re.M)==re.findall(rx,t,re.M),p.name
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
    changed[p]=t
edit('TripleLocalization','7f09a229ac25b292f0e8f44cd320bf9be759f6fc2c64669870ac0748da05494e',[
('    simpa only [a,Rat.cast_intCast,term] using hm','''    have he : (fun i : Fin (2*m+1) => (a i : ℂ)*(root m)^i.val) = term m c := by
      funext i
      simp only [a,Rat.cast_intCast,BlockLocalization.term]
    rw [he]
    exact hm'''),
('      obtain ⟨i,hi,hei⟩ := hcover (0 : Fin d)','''      obtain ⟨i,hi,hei⟩ := hcover ⟨0,by omega⟩
      change E i=0 at hei'''),
('    have hjlt : j.val/g<3 := (Nat.div_lt_iff_lt_mul hg).mpr (by have h := j.isLt; rw [hn] at h; simpa [Nat.mul_comm] using h)','''    have hjlt : j.val/g<3 := (Nat.div_lt_iff_lt_mul hg).mpr (by
      calc
        j.val < 2*m+1 := j.isLt
        _ = g*3 := hn
        _ = 3*g := Nat.mul_comm _ _)''')])
edit('EvenParity','94bb64ab21ac0c5b9fc2c5286cdb12178f9a88516c8eab6e3643eaa7b51a9630',[
('    field_simp [h,h2] <;> ring_nf <;> field_simp [h,h2] <;> ring','''    have h3 : 1+(m:ℂ) ≠ 0 := by simpa [add_comm] using h
    field_simp [h,h2] <;> ring_nf <;> field_simp [h,h2,h3] <;> ring
    all_goals first
      | calc
          (1:ℂ) = (1+(m:ℂ))*(1+(m:ℂ))⁻¹ := (mul_inv_cancel₀ h3).symm
          _ = _ := by ring
      | field_simp [h3] <;> ring''')])
edit('CentralPureTransport','766919c78d08da7c4c5174457e0e26b84af7b8b0bb6d9b1d331f0b5df9e2ff6a',[
('  simp only [fold,hm]','  simp only [fold,hm] <;> rfl'),
('  obtain ⟨hV,hV\'⟩ := label_range s hs v','''  obtain ⟨hV,hV'⟩ := label_range s hs v
  change 0<U at hU
  change 2*U<q at hU'
  change 0<V at hV
  change 2*V<q at hV' '''.rstrip()),
('    simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left hU\' hg','''    rw [show 2*(g*U)=g*(2*U) by ring]
    exact Nat.mul_lt_mul_of_pos_left hU' hg'''),
('    simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left hV\' hg','''    rw [show 2*(g*V)=g*(2*V) by ring]
    exact Nat.mul_lt_mul_of_pos_left hV' hg'''),
('      simp [fold,show q≠0 by dsimp [q]; omega,show 0≠U by omega,show 0≠V by omega]','''      have hU0 : 0≠U := Nat.ne_of_lt hU
      have hV0 : 0≠V := Nat.ne_of_lt hV
      simp [fold,hU0,hV0]'''),
('      Fintype.card_fin,nsmul_eq_mul,← Finset.sum_mul]','      Fintype.card_fin,nsmul_eq_mul,← Finset.sum_mul,← Finset.mul_sum]'),
('        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)\n    omega','''        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [hwz] at hi
    have hz : (c i).natAbs=0 := Nat.eq_zero_of_le_zero hi
    change c i=0
    simpa using hz''')])
for p,t in changed.items():
    p.write_text(t,encoding='utf-8'); print('REPAIR',p.name)
print('PASS guarded source-hash repairs; no imports or audit targets changed')
