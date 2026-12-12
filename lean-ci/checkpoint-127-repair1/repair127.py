#!/usr/bin/env python3
"""Apply run-48788466903 repairs to the assembled candidate, not the frozen baseline."""
from pathlib import Path
import re, sys
root=Path(sys.argv[1]); baseline=Path(sys.argv[2]); src=root/'PathUAM'
base=set(re.findall(r'^import PathUAM\.(\w+)\s*$',baseline.read_text(encoding='utf-8-sig'),re.M))
assert len(base)==75
changed={}
def unique(s,old,new):
    assert s.count(old)==1, repr(old)
    return s.replace(old,new)
def edit(suffix,changes):
    matches=list(src.glob('*'+suffix+'.lean')); assert len(matches)==1, suffix
    p=matches[0]; assert p.stem not in base, p.name
    s=changed.get(p,p.read_text(encoding='utf-8-sig'))
    for old,new in changes: s=unique(s,old,new)
    changed[p]=s
# Preserve comments as ordinary comments where Lean 4.36 parses a docstring
# followed by a scoped command as an invalid declaration.
for p in sorted(src.glob('*.lean')):
    if p.stem in base: continue
    s=p.read_text(encoding='utf-8-sig')
    t,n=re.subn(r'/--((?:(?!-/).)*?-/)(?=\s*set_option\b)',r'/-\1',s,flags=re.S)
    if n: changed[p]=t
edit('EvenSpectrum',[
 ('  simp [targetGram,delta,h,pairMoment,neg_div]', '  simp [targetGram,delta,h,pairMoment] <;> ring'),
 ('  simp only [targetGram,delta,if_pos rfl,mul_one,sign_sq]\n  field_simp <;> ring', '  simp [targetGram,delta,sign_sq] <;> field_simp <;> ring')])
edit('PureAxisCases',[
 ('        simp [h1,h2]\n      · simp [h1]\n    · have hxne', '        simp [h1,h2,hne]\n      · simp [h1]\n    · have hxne'),
 ("    simp [h,h']\n  · simp [h]\n\n/-- Full single noncentral", "    simp [h,h',hLK]\n  · simp [h]\n\n/-- Full single noncentral")])
edit('EvenCentralArrays',[
 ("  simp only [ha',hb',hc',hd',he',if_pos ⟨hm,hw⟩] at h5", "  have hcond : mixed (a,b,c,d,e) ∧ mass anti (a,b,c,d,e) ≤ 10 := ⟨hm,hw⟩\n  simp only [ha',hb',hc',hd',he',if_pos hcond] at h5")])
# Every write is delayed until every guarded replacement has matched.
for p,s in sorted(changed.items()):
    original=p.read_text(encoding='utf-8-sig')
    assert re.findall(r'^#print axioms (\S+)\s*$',original,re.M)==re.findall(r'^#print axioms (\S+)\s*$',s,re.M),p.name
    assert re.findall(r'^import .+$',original,re.M)==re.findall(r'^import .+$',s,re.M),p.name
    p.write_text(s,encoding='utf-8')
    print('REPAIR',p.name)
print('PASS patched',len(changed),'candidate modules; frozen modules, imports, audit commands unchanged')
