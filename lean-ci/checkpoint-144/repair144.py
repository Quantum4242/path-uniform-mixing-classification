#!/usr/bin/env python3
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
edit('EvenFourier','0b63871da88fab55c62f62c4340d9da1b51d4313346b15d73e3c41bc30a7b112',[
('exact (weight_add _ _).trans (by rw [unit_weight,unit_weight])','exact (weight_add _ _).trans (by simp only [unit_weight] <;> decide)',1),
('trialRead b (hit a) 0-trialRead b freeHit 0','trialRead b (hit a) (0 : Vec n)-trialRead b freeHit (0 : Vec n)',1)])
edit('EvenAntiTransport','70816c5a376a3da4c2a3afadaaee41ec1bcd8078c3c65b91705ff9af4a44cace',[
('  simpa only [Nat.mul_comm q p] using scaled_mod q p j.val (NeZero.pos q) (NeZero.pos p) j.isLt','''  change p*((q-j.val)%q)=(p*q-p*j.val)%(p*q)
  simpa only [Nat.mul_comm q p] using scaled_mod q p j.val (NeZero.pos q) (NeZero.pos p) j.isLt''',1),
('      rw [hadd i j]','''      have hh : A i j=A i 0+A 0 j := hadd i j
      rw [hh]''',1)])
edit('TripleModelOccupancy','f67e167f2b4166c7bf41aff60171273540778ebf1619e55d4a42e079b2a9e2bb',[
('    by_cases h : a=e <;> simp [h1,hne,h] at ha','''    by_cases he : a=e
    · subst e
      simp [h1,hne] at ha
    · simp [h1,hne,he] at ha''',1),
('    by_cases h : c=d <;> simp [Ne.symm h1,hne,h] at hc','''    by_cases hd : c=d
    · exact h1 (hA.trans hd.symm)
    · simp [Ne.symm h1,hne,hd] at hc''',1)])
edit('TripleCountCodes','bc87fa97cd8faf54dd600b346ff46a12ee1e585676dc4ee90d218a9bfdc60b08',[
('      norm_num at hD; omega\n    · simpa [fitSimple','''      have hz : ((doubled v).card:ℤ)=0 := hD.trans (by norm_num)
      exact_mod_cast hz
    · simpa [fitSimple''',2),
('    simp [PairCode,Finset.card_powersetCard]','    simp [PairCode,Finset.card_powersetCard] <;> decide',1)])
edit('EvenReadout','e7bfe80da47539377fbd096b608a4beadcd34d0413fc8eeac5e9ce9ed3763457',[
('namespace PathUAM.EvenReadout\n','namespace PathUAM.EvenReadout\nset_option maxHeartbeats 2000000\n',1),
('    simpa only [f,mul_assoc,moment_on_flow] using (coord (some x)).trans (hM x)','''    have he' := (coord (some x)).trans (hM x)
    change (∑ i, p i*(ρ (Phase.flow a (t i))*moment x (Phase.flow a (t i))))=y x at he'
    simp only [a,moment_on_flow] at he' ⊢
    simpa only [mul_assoc] using he' '''.rstrip(),1),
(' (code x)',' (EvenMarks.code x)',3),
('[code,','[EvenMarks.code,',4)])
for p,t in changes.items():
    p.write_text(t); print('REPAIR',p.name)
print('PASS five source-hash guarded repairs; imports and named audit targets unchanged')
