#!/usr/bin/env python3
"""Repair both independently failed modules from run 48959584837."""
from pathlib import Path
import hashlib, re, sys
w=Path(sys.argv[1]); src=w/'PathUAM'; baseline=Path(sys.argv[2])
frozen=set(re.findall(r'^import PathUAM\.(\w+)\s*$',baseline.read_text(encoding='utf-8-sig'),re.M)); assert len(frozen)==75
changed={}
def edit(suffix,digest,changes):
    fs=list(src.glob('*'+suffix+'.lean')); assert len(fs)==1,suffix
    p=fs[0]; assert p.stem not in frozen
    raw=p.read_bytes(); assert hashlib.sha256(raw).hexdigest()==digest,p.name
    s=raw.decode('utf-8'); t=s
    for old,new,count in changes:
        assert t.count(old)==count,(p.name,old,t.count(old)); t=t.replace(old,new)
    for rx in (r'^import .+$',r'^#print axioms .+$'):
        assert re.findall(rx,s,re.M)==re.findall(rx,t,re.M),p.name
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M),p.name
    changed[p]=t
edit('TripleMixedSplit','c378fb755e59b35254dcf9e41a65a0c8dc33356ec48d97caa28a97f16c101ecb',[
('    rw [← (fold_zero g (idx m (j,e)).val hg),he]\n    rfl', '''    have hiff : fold g (j.val+1)=0 ↔ (idx m (j,e)).val%g=0 := by
      rw [← he]
      exact fold_zero g (idx m (j,e)).val hg
    by_cases hmod : (idx m (j,e)).val%g=0
    · simp [outside,hmod,hiff.mpr hmod]
    · have hf : fold g (j.val+1)≠0 := fun h => hmod (hiff.mp h)
      simp [outside,hmod,hf]''',1),
('  have hg : 0<g := by by_contra! h; have : g=0 := by omega; simp [this] at hn','''  have hg : 0<g := by
    by_contra h
    have hg0 : g=0 := by omega
    rw [hg0,zero_mul] at hn
    omega''',2),
("    have hjlt : j.val/(g*p)<3 := (Nat.div_lt_iff_lt_mul hh).mpr (by have h := j.isLt; rw [hn'] at h; simpa [Nat.mul_comm] using h)",'''    have hjlt : j.val/(g*p)<3 := (Nat.div_lt_iff_lt_mul hh).mpr (by
      calc
        j.val < 2*m+1 := j.isLt
        _ = (g*p)*3 := hn'
        _ = 3*(g*p) := Nat.mul_comm _ _)''',1),
('    have H := (mem_support m (center g v) i).mp hi\n    omega','''    have H := (mem_support m (center g v) i).mp hi
    change 1≤(lift m (center g v) i).natAbs
    exact Nat.pos_of_ne_zero (fun hz => H (Int.natAbs_eq_zero.mp hz))''',1),
('Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)','Finset.single_le_sum (f:=fun i : Fin b => (a i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)',1),
('Finset.single_le_sum (fun _ _ => Nat.zero_le _) hjm','Finset.single_le_sum (f:=fun i : Fin b => (a i).natAbs) (fun _ _ => Nat.zero_le _) hjm',1)])
edit('EvenBlockLocalization','e6d58077bac89872e7e858de5ac359e77e0fa0706b70f446f1fe1d5bd3ff6347',[
('    simpa only [Rat.cast_intCast,term] using hm','''    have he : (fun i : Fin (modulus m) => ((lift m c i : ℚ):ℂ)*root m^i.val) = term m c := by
      funext i
      simp only [Rat.cast_intCast,term]
    rw [he]
    exact hm''',1)])
for p,t in changed.items():
    p.write_text(t,encoding='utf-8'); print('REPAIR',p.name)
print('PASS two guarded candidate repairs; frozen source and named audits unchanged')
