#!/usr/bin/env python3
from pathlib import Path
import re,sys,hashlib
w=Path(sys.argv[1]); src=w/'PathUAM'
base=Path(sys.argv[2])
frozen=set(re.findall(r'^import PathUAM\.(\w+)\s*$',base.read_text(encoding='utf-8-sig'),re.M)); assert len(frozen)==75
edits={
  "EvenReadCertificate": [
    [
      "      by_cases hz : asHist h 0+((d::ds).length:ℤ)<0",
      "      by_cases hz : asHist h 0 + ((ds.length:ℕ):ℤ) + 1 < 0\n      all_goals have hz' : (asHist h 0 + ((ds.length:ℕ):ℤ) + 1 < 0) ↔ (asHist h 0 + (((ds.length:ℕ):ℤ) + 1) < 0) := by omega"
    ],
    [
      "      · simp [layer,semantic,readP,Expr.val,hz]",
      "      · have hzz := hz'.mp hz\n        simp [layer,semantic,readP,Expr.val,hzz]"
    ],
    [
      "      simp only [layer,semantic,readP,if_neg hz,Expr.val,value_plus,value_sumP,sumE_val]",
      "      have hzz := fun hh => hz (hz'.mpr hh)\n      simp only [layer,semantic,readP,List.length_cons,Nat.cast_add,Nat.cast_one,if_neg hzz,Expr.val,value_plus,value_sumP,sumE_val]"
    ],
    [
      "if j<i then",
      "if j < i then"
    ],
    [
      "∃ j, j<i ∧",
      "∃ j, j < i ∧"
    ],
    [
      "  | h i ih =>",
      "  | ind i ih =>"
    ],
    [
      "    have h := Nat.mod_add_div j B\n    omega",
      "    have h := Nat.mod_add_div j B\n    simpa [Nat.add_comm,Nat.mul_comm] using h"
    ]
  ],
  "EvenPrimeSectorPacking": [
    [
      "      rw [Finset.biUnion_insert,Finset.card_union_of_disjoint hd,hS,hj,",
      "      rw [Finset.biUnion_insert]\n      change (S ∪ J.biUnion id).card = (insert S J).card * p\n      rw [Finset.card_union_of_disjoint hd,hS,hj,"
    ]
  ]
}
out={}
for name in list(edits)+['EvenMarkCoverage','EvenSelectedAxis']:
    ps=list(src.glob('*'+name+'.lean')); assert len(ps)==1,name
    p=ps[0]; assert p.stem not in frozen
    raw=p.read_bytes(); s=raw.decode(); t=s
    if name=='EvenReadCertificate':
        assert hashlib.sha256(raw).hexdigest()=='5a23d5ebed43179d51b8bd8d9b8da259a6a0952bf516d1139c3e90a1c19966c3'
    for a,b in edits.get(name,[]):
        assert t.count(a)==1,(name,a,t.count(a)); t=t.replace(a,b)
    if name=='EvenMarkCoverage':
        t,n=re.subn(r'(?<![\w.])code\b','EvenMarks.code',t)
        assert n>=20,(name,n)
    if name=='EvenSelectedAxis':
        lines=t.splitlines()
        for i in [131,124]:
            old=lines[i]
            assert 'rw [hadd i j' in old,(name,i+1,old)
            indent=old[:len(old)-len(old.lstrip())]
            lines[i]=indent+'have he : A i j=A i 0+A 0 j := hadd i j\n'+old.replace('hadd i j','he',1)
        t='\n'.join(lines)+'\n'
    for rx in (r'^import .+$',r'^#print axioms .+$'):
        assert re.findall(rx,s,re.M)==re.findall(rx,t,re.M),name
    clean=re.sub(r'/-(?:(?!-/).)*-/|--[^\n]*','',t,flags=re.S)
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',clean,re.M),name
    out[p]=t
for p,t in out.items():
    p.write_text(t); print('REPAIR',p.name)
print('PASS four targeted candidate repairs')
