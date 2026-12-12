#!/usr/bin/env python3
"""Apply guarded candidate repairs to the five diagnostic modules from run 48972143832."""
from pathlib import Path
import hashlib,re,sys
w=Path(sys.argv[1]); src=w/'PathUAM'; base=Path(sys.argv[2])
frozen=set(re.findall(r'^import PathUAM\.(\w+)\s*$',base.read_text(encoding='utf-8-sig'),re.M)); assert len(frozen)==75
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
edit('EvenHistogramRead','10f80f6d56ed23eab5bf278e62dd69881bd96d86f0d1680f077300a3ffea78fb',[
('    simp [indicator,hn] at hp\n','    simp [indicator,hn] at hp\n    norm_num at hp\n',1),
('simp [scaledRead,read,freeHit,counts_zero_iff]','simp [scaledRead,EvenFourier.read,freeHit,counts_zero_iff]',1),
('simp only [List.length_cons,pow_succ,read,← Finset.mul_sum]','simp only [List.length_cons,pow_succ,EvenFourier.read,← Finset.mul_sum]',1)])
edit('EvenPureAxis','be601e3436f6ad8cebf27d666bad5604696c595c9c8da8fe67d7c9262d3e6e84',[
('      rw [hadd i j,H i,zero_add]','      have he : A i j=A i 0+A 0 j := hadd i j\n      rw [he,H i,zero_add]',1),
('      rw [hadd i j,H j,add_zero]','      have he : A i j=A i 0+A 0 j := hadd i j\n      rw [he,H j,add_zero]',1)])
edit('EvenSignedCost','0de10643d913bcab378f9179f1467bb817a21c7a13e9b637d848c6555a67577c',[
('simp only [read, ih v]','simp only [EvenFourier.read, ih v]',1),
('  simp [hit, Phase.freq, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]','''  have hf : Phase.freq a (-v) = -Phase.freq a v := by
    simp [Phase.freq,Pi.neg_apply,Int.cast_neg,neg_mul,Finset.sum_neg_distrib]
  by_cases h : Phase.freq a v=0
  · have hn : Phase.freq a (-v)=0 := by rw [hf,h,neg_zero]
    simp only [hit,if_pos h,if_pos hn]
  · have hn : Phase.freq a (-v)≠0 := by simpa only [hf,neg_ne_zero] using h
    simp only [hit,if_neg h,if_neg hn]''',1),
('trialRead b (hit a) 0-trialRead b freeHit 0','trialRead b (hit a) (0 : Vec n)-trialRead b freeHit (0 : Vec n)',1),
('      rw [hp,hm]\n      ring','      rw [hp,hm] <;> ring',1)])
edit('TripleShiftSum','367c2510a470349b613025a4807f42a03a169bfbcd9ab5b888b0b9cce1899f0f',[
('simp [pairCode,shiftValue,unit,Pi.sub_apply,h₁,h₂]','simp [pairCode,shiftValue,unit,Pi.sub_apply,h₁,h₂,hn,Ne.symm hn]',3)])
edit('EvenReadout','9f7c5c52ccfb534c850931ae389f9a7f37adb071a7189d8c0dc595902e8c7b5a',[
('fun i j e => Fin.ext (congrArg Fin.val e)','fun i j e => Fin.ext (congrArg (fun x : Fin (2*m+1) => x.val) e)',1)])
# Same ambiguity as the now-observed failures above, in an already-blocked module.
edit('EvenPatternSymmetry','4b8debd838c42a6e78eefb8eb509817b3a8e57a8e588deab12012ccab460110d',[
('simp [read,freeHit,move_zero_iff]','simp [EvenFourier.read,freeHit,move_zero_iff]',1),
('simp only [read,ih v]','simp only [EvenFourier.read,ih v]',1)])
for p,t in changes.items():
    p.write_text(t); print('REPAIR',p.name)
print('PASS six source-hash guarded repairs (five failed modules and one preventive fix); imports and named audit targets unchanged')
