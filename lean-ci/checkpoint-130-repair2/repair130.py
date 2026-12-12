#!/usr/bin/env python3
"""Guarded repair of the four failed candidate modules in run 48932688734."""
from pathlib import Path
import sys,re
root=Path(sys.argv[1]); base=Path(sys.argv[2]); src=root/'PathUAM'
baseline=set(re.findall(r'^import PathUAM\.(\w+)\s*$',base.read_text(encoding='utf-8-sig'),re.M))
assert len(baseline)==75
changes={}
def edit(suffix,pairs):
    fs=list(src.glob('*'+suffix+'.lean')); assert len(fs)==1,suffix
    p=fs[0]; assert p.stem not in baseline,p.name
    s=p.read_text(encoding='utf-8-sig'); t=s
    for a,b in pairs:
        assert t.count(a)==1,(p.name,a)
        t=t.replace(a,b)
    for rx in (r'^#print axioms .+$',r'^import .+$'):
        assert re.findall(rx,s,re.M)==re.findall(rx,t,re.M),p.name
    changes[p]=t
edit('TripleArrayTransport',[(
'  simp [F] at h\n  simp at hle\n  omega',
'''  have hm : F (-1)=0 := by norm_num [F]
  have h2 : F (-2)=1 := by norm_num [F]
  have h0 : F 0=1 := by norm_num [F]
  have h1 : F 1=1 := by norm_num [F]
  rw [hm,h2,h0,h1] at h
  simp only [mul_zero,sub_zero,mul_one,zero_add] at h
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hle
  omega''')])
edit('PureAxisCases',[(
'        · by_cases hj : k=j <;> simp [hk,hj]',
'        · by_cases hj : k=j <;> simp [hk,hj,Ne.symm hij]')])
edit('EvenParity',[(
'''    have h : (m:ℂ)+1 ≠ 0 := by exact_mod_cast (show m+1≠0 by omega)
    field_simp <;> ring''',
'''    have h : (m:ℂ)+1 ≠ 0 := by exact_mod_cast (show m+1≠0 by omega)
    have h2 : (2:ℂ)+(m:ℂ)*2 ≠ 0 := by
      rw [show (2:ℂ)+(m:ℂ)*2 = ((m:ℂ)+1)*2 by ring]
      exact mul_ne_zero h (by norm_num)
    field_simp [h,h2] <;> ring_nf <;> field_simp [h,h2] <;> ring'''),(
'  rw [Phase.haar_character,Phase.haar_character,Phase.haar_character,relation_split]\n  split_ifs <;> simp_all',
'''  rw [Phase.haar_character,Phase.haar_character,Phase.haar_character]
  by_cases h : Phase.freq (energy m) (mask m false c)=0 <;>
    by_cases k : Phase.freq (energy m) (mask m true c)=0 <;>
    simp [relation_split m c,h,k]''')])
edit('EvenAntiSupport',[(
'''  by_cases ha : a=0 <;> by_cases hb : b=0 <;>
    by_cases hp : a+b=0 <;> by_cases hm : a-b=0 <;>
    simp [nz,ha,hb,hp,hm] at * <;> omega''',
'''  by_cases ha : a=0
  · subst a
    by_cases hb : b=0 <;> norm_num [nz,hb]
  by_cases hb : b=0
  · subst b
    norm_num [nz,ha]
  by_cases hp : a+b=0
  · have hm : a-b≠0 := by omega
    norm_num [nz,ha,hb,hp,hm]
  · by_cases hm : a-b=0 <;> norm_num [nz,ha,hb,hp,hm]'''),(
'    simpa only [reflect_idx,b] using hB (idx s (j,false))',
'''    have h := hB (idx s (j,false))
    rw [reflect_idx] at h
    change B (idx s (j,true)) = -B (idx s (j,false)) at h
    exact h'''),(
'    simp only [hB0,hB\',add_zero,add_neg_eq_sub,b]',
'    simp only [hB0,hB\',add_zero,sub_eq_add_neg,b]')])
assert len(changes)==4
for p,t in changes.items():
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M),p.name
for p,t in changes.items():
    p.write_text(t,encoding='utf-8'); print('REPAIR',p.name)
print('PASS all four guarded repairs, import and audit identities preserved')
