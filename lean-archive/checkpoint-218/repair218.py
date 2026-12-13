#!/usr/bin/env python3
"""CP218 repairs for three concrete CP215 failures.
Apply after CP214/215/216/217 overlays. Preserve all audit targets.
Other failed modules will be inspected from effective source windows.
"""
from pathlib import Path
import sys,re
w=Path(sys.argv[1])/'PathUAM'
def patch(name, pairs):
    p=w/(name+'.lean')
    s=p.read_text()
    old=s
    for a,b,n in pairs:
        assert s.count(a)==n,(name,a,s.count(a),n)
        s=s.replace(a,b)
    assert s!=old
    assert re.findall(r'^#print axioms (\S+)',s,re.M)==re.findall(r'^#print axioms (\S+)',old,re.M)
    p.write_text(s)
    print('PATCH',name)
patch('PathEvenPhysicalSectorDensity',[
    ('norm_num [EvenBudget.minN,hb] <;> linarith',
     'norm_num [EvenBudget.minN,EvenBudget.bias,hb] <;> linarith',2)])
patch('PathEvenSectorFourier',[
    ('''  rw [Phase.haar_character,Phase.haar_character,Phase.haar_character,sector_freq_split]
  by_cases hu : Phase.freq (sectorEnergy m false) u=0 <;>
    by_cases hv : Phase.freq (sectorEnergy m true) v=0 <;> simp [hu,hv]''',
     '''  rw [Phase.haar_character,Phase.haar_character,Phase.haar_character]
  by_cases hu : Phase.freq (sectorEnergy m false) u=0 <;>
    by_cases hv : Phase.freq (sectorEnergy m true) v=0 <;>
    simp [sector_freq_split,hu,hv]''',1),
    ('''  rw [integral_finsetSum S (fun i _ =>
    (continuous_const.mul (continuous_character_eval a (u i))).integrable_of_hasCompactSupport
      (μ := Phase.law a) (HasCompactSupport.of_compactSpace _))]
  simp_rw [integral_const_mul]''',
     '''  let F (i : ι) (z : Phase.group a) : ℂ := A i*(Phase.char (u i) z.val:ℂ)
  have hf (i : ι) : Integrable (F i) (Phase.law a) :=
    ((continuous_character_eval a (u i)).integrable_of_hasCompactSupport
      (μ := Phase.law a) (HasCompactSupport.of_compactSpace _)).const_mul (A i)
  change (∫ z, ∑ i ∈ S, F i z ∂Phase.law a) = _
  calc
    _ = ∑ i ∈ S, ∫ z, F i z ∂Phase.law a :=
      integral_finsetSum S (fun i _ => hf i)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact integral_const_mul (A i) (fun z : Phase.group a => (Phase.char (u i) z.val:ℂ))''',1)])
patch('PathEvenPatternOrbit',[
    ('''  unfold histogram
  rw [Fintype.card_congr E]
  simp''',
     '''  unfold histogram
  exact (Fintype.card_congr E).trans (Fintype.card_coe _)''',1)])
print('CP218 repair targets unchanged; candidate only')
