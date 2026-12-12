#!/usr/bin/env python3
from pathlib import Path
import hashlib,re,sys
w=Path(sys.argv[1]); src=w/'PathUAM'
frozen=set(re.findall(r'^import PathUAM\.(\w+)\s*$',Path(sys.argv[2]).read_text(encoding='utf-8-sig'),re.M))
assert len(frozen)==75
edits={
  "EvenLargeCenter": [
    [
      "  have hrc : R.card=6 := by omega",
      "  have hCR : C.card≤R.card := Finset.card_le_card hC\n  have hrc : R.card=6 := by omega"
    ]
  ],
  "EvenPrimePairMass": [
    [
      "  rw [← h,Finset.card_image_of_injOn (fun _ _ _ _ e => idx_injective m e)]",
      "  calc\n    (selected C).card = ((selected C).image (idx m)).card :=\n      (Finset.card_image_of_injOn (fun _ _ _ _ e => idx_injective m e)).symm\n    _ = C.card := congrArg Finset.card h"
    ],
    [
      "  interval_cases p <;> interval_cases A <;> norm_num at hp hb ⊢",
      "  interval_cases p <;> interval_cases A <;> norm_num at *"
    ]
  ],
  "EvenMarkCoverage": [
    [
      "  simp [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool,signedCode,add_comm]",
      "  simp only [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool,signedCode]\n  congr 1\n  apply Finset.sum_congr rfl\n  intro x _\n  exact add_comm _ _"
    ]
  ],
  "TripleFinalBudget": [
    [
      "  · have hc : FreeMoments.charge (code (Sum.inl ⟨(i,j),h⟩))=0 := by\n      simp [FreeMoments.charge,code,unit,Pi.sub_apply,Finset.sum_sub_distrib]\n    simp [hc,pathTarget,ht]\n  · have hc : FreeMoments.charge (code (Sum.inr ⟨(i,j),h⟩))=2 := by\n      simp [FreeMoments.charge,code,unit,Pi.add_apply,Finset.sum_add_distrib]\n    simp [hc,pathTarget]",
      "  · have hc : FreeMoments.charge (OddMoments.code (Sum.inl ⟨(i,j),h⟩))=0 := by\n      simp [FreeMoments.charge,OddMoments.code,OddMoments.unit,Pi.sub_apply,Finset.sum_sub_distrib]\n    have ht' : -(normalizer b * ((3 * (b:ℝ) + 1)⁻¹ * 2⁻¹)) = acrossMoment b := by\n      rw [← ht]\n      push_cast\n      field_simp <;> ring\n    simp [hc,pathTarget,ht']\n  · have hc : FreeMoments.charge (OddMoments.code (Sum.inr ⟨(i,j),h⟩))=2 := by\n      simp [FreeMoments.charge,OddMoments.code,OddMoments.unit,Pi.add_apply,Finset.sum_add_distrib]\n    simp [hc,pathTarget]"
    ]
  ]
}
hashes={'EvenLargeCenter':'5caef38d680b41684835b33c6f75b3424cac106eeb10aabe18ee52134d0552ac','TripleFinalBudget':'eec6348ac2e7296c7f5059a964ecee0638f2444c75d6fc37070c3c81c78327f5'}
out={}
for name,replacements in edits.items():
    files=list(src.glob('*'+name+'.lean')); assert len(files)==1,name
    p=files[0]; assert p.stem not in frozen
    raw=p.read_bytes()
    if name in hashes: assert hashlib.sha256(raw).hexdigest()==hashes[name],name
    s=raw.decode(); t=s
    for a,b in replacements:
        assert t.count(a)==1,(name,a,t.count(a))
        t=t.replace(a,b)
    for rx in (r'^import .+$',r'^#print axioms .+$'):
        assert re.findall(rx,s,re.M)==re.findall(rx,t,re.M),name
    clean=re.sub(r'/-(?:(?!-/).)*-/|--[^\n]*','',t,flags=re.S)
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',clean,re.M),name
    out[p]=t
for p,t in out.items():
    p.write_text(t); print('REPAIR',p.name)
print('PASS four guarded repairs')
