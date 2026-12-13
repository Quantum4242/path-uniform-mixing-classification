import PathUAM.PathEvenPhysicalProduct

/-! DP III §2: transport the physical marks through the canonical parity
embeddings and match the exact path spectral targets. All conclusions
refer to the full physical density; the existing finite-time readout is
the only final bridge. Candidate source, not yet kernel certified. -/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace PathUAM.EvenSectorFourier
open EvenParity EvenGlobalCover EvenSpectrum

theorem extend_zero {m n : ℕ} (e : Fin n ↪ Fin m) :
    extend e (0 : Fin n → ℤ)=0 := by
  funext j
  by_cases h : ∃ i,e i=j <;> simp [extend,h]

theorem extend_add {m n : ℕ} (e : Fin n ↪ Fin m) (u v : Fin n → ℤ) :
    extend e (u+v)=extend e u+extend e v := by
  funext j
  by_cases h : ∃ i,e i=j <;> simp [extend,h,Pi.add_apply]

theorem extend_neg {m n : ℕ} (e : Fin n ↪ Fin m) (u : Fin n → ℤ) :
    extend e (-u)=-extend e u := by
  funext j
  by_cases h : ∃ i,e i=j <;> simp [extend,h,Pi.neg_apply]

theorem extend_sub {m n : ℕ} (e : Fin n ↪ Fin m) (u v : Fin n → ℤ) :
    extend e (u-v)=extend e u-extend e v := by
  simp [sub_eq_add_neg,extend_add,extend_neg]

theorem extend_unit {m n : ℕ} (e : Fin n ↪ Fin m) (i : Fin n) :
    extend e (OddMoments.unit i)=OddMoments.unit (e i) := by
  funext j
  by_cases h : ∃ k,e k=j
  · obtain ⟨k,rfl⟩ := h
    rw [extend_apply]
    simp [OddMoments.unit,e.injective.eq_iff]
  · rw [extend_outside e _ j h]
    have hne : j≠e i := fun h' => h ⟨i,h'.symm⟩
    simp [OddMoments.unit,hne,Ne.symm hne]

theorem sector_rep (m : ℕ) (j : Fin m) :
    ∃ s : Bool,∃ i : Fin (sectorSize m s),sectorEmbedding m s i=j := by
  let s : Bool := decide ((j.val+1)%2=1)
  have h : (j.val+1)%2=(if s then 1 else 0) := by
    by_cases h' : (j.val+1)%2=1 <;> simp [s,h'] <;> omega
  obtain ⟨i,_,hi⟩ := Finset.mem_map.mp (sectorEmbedding_complete m s j h)
  exact ⟨s,i,hi⟩

theorem sector_sign (m : ℕ) (s : Bool) (i : Fin (sectorSize m s)) :
    Spectrum.signMode (positive m (sectorEmbedding m s i))=
      if s then (1:ℝ) else -1 := by
  change (-1:ℝ)^(2*i.val+(if s then 0 else 1))=_
  rw [pow_add,pow_mul]
  cases s <;> norm_num

theorem center_sign (m : ℕ) :
    Spectrum.signMode (center m)=if (m+1)%2=1 then (1:ℝ) else -1 := by
  change (-1:ℝ)^m=_
  by_cases h : (m+1)%2=1
  · simp only [h,if_true]
    conv_lhs => rw [show m=2*(m/2) by omega,pow_mul]
    norm_num
  · simp only [h,if_false]
    conv_lhs => rw [show m=2*(m/2)+1 by omega,pow_add,pow_mul]
    norm_num

theorem pair_target_sectors (m : ℕ) (s t : Bool)
    (i : Fin (sectorSize m s)) (j : Fin (sectorSize m t)) :
    pairMoment (positive m (sectorEmbedding m s i)) (positive m (sectorEmbedding m t j))=
      if s=t then -1/(2*(m:ℝ)+1) else 0 := by
  have hN : (2*(m:ℝ)+1)≠0 := by positivity
  cases s <;> cases t <;>
    simp [pairMoment,sector_sign] <;> push_cast <;> field_simp [hN] <;> ring

theorem center_target_sector (m : ℕ) (s : Bool) (i : Fin (sectorSize m s)) :
    pairMoment (positive m (sectorEmbedding m s i)) (center m)=
      -EvenBudget.bias (sectorBias m s)/(2*(m:ℝ)+1) := by
  have hN : (2*(m:ℝ)+1)≠0 := by positivity
  cases s <;> by_cases h : (m+1)%2=1 <;>
    simp [pairMoment,sector_sign,center_sign,sectorBias,EvenBudget.bias,h] <;>
    push_cast <;> field_simp [hN] <;> ring

theorem cosine_neg_vec {n : ℕ} (a : Fin n → ℝ) (u : Fin n → ℤ)
    (z : Phase.group a) : Phase.cosine a (-u) z=Phase.cosine a u z := by
  simp [Phase.cosine,char_neg,Circle.coe_inv_eq_conj]

theorem cosine_zero_vec {n : ℕ} (a : Fin n → ℝ) (z : Phase.group a) :
    Phase.cosine a 0 z=1 := by
  simp [Phase.cosine,Phase.char,Pi.zero_apply]

def fullMoment (m : ℕ) (u : Fin m → ℤ) : ℝ :=
  ∫ z, physicalDensity m z*Phase.cosine (energy m) u z ∂Phase.law (energy m)

def sectorMoment (m : ℕ) (s : Bool) (u : Fin (sectorSize m s) → ℤ) : ℝ :=
  ∫ z, physicalSector m s z*Phase.cosine (sectorEnergy m s) u z ∂Phase.law (sectorEnergy m s)

theorem fullMoment_neg (m : ℕ) (u : Fin m → ℤ) :
    fullMoment m (-u)=fullMoment m u := by
  simp [fullMoment,cosine_neg_vec]

theorem sectorMoment_neg (m : ℕ) (s : Bool) (u : Fin (sectorSize m s) → ℤ) :
    sectorMoment m s (-u)=sectorMoment m s u := by
  simp [sectorMoment,cosine_neg_vec]

theorem sectorMoment_pull (m : ℕ) (s : Bool) (hm : 70≤m) (h3 : ¬3∣modulus m)
    (u : Fin (sectorSize m s) → ℤ) :
    fullMoment m (extend (sectorEmbedding m s) u)=sectorMoment m s u := by
  cases s
  · have h := physicalDensity_factor m u 0
    simpa [fullMoment,sectorMoment,extend_zero,cosine_zero_vec,
      physicalSector_mass m true hm h3] using h
  · have h := physicalDensity_factor m 0 u
    simpa [fullMoment,sectorMoment,extend_zero,cosine_zero_vec,
      physicalSector_mass m false hm h3] using h

theorem sectorMoment_sum (m : ℕ) (s : Bool) (hm : 70≤m) (h3 : ¬3∣modulus m)
    (i j : Fin (sectorSize m s)) :
    sectorMoment m s (OddMoments.unit i+OddMoments.unit j)=-1/(2*(m:ℝ)+1) := by
  rcases lt_trichotomy i j with hij|rfl|hji
  · exact physicalSector_mark m s hm h3
      (Sum.inr (Sum.inr (⟨(i,j),hij⟩,false)))
  · exact physicalSector_mark m s hm h3 (Sum.inl i)
  · rw [add_comm]
    exact physicalSector_mark m s hm h3
      (Sum.inr (Sum.inr (⟨(j,i),hji⟩,false)))

theorem sectorMoment_diff (m : ℕ) (s : Bool) (hm : 70≤m) (h3 : ¬3∣modulus m)
    (i j : Fin (sectorSize m s)) (hne : i≠j) :
    sectorMoment m s (OddMoments.unit i-OddMoments.unit j)=-1/(2*(m:ℝ)+1) := by
  rcases lt_or_gt_of_ne hne with hij|hji
  · exact physicalSector_mark m s hm h3
      (Sum.inr (Sum.inr (⟨(i,j),hij⟩,true)))
  · rw [show OddMoments.unit i-OddMoments.unit j=
      -(OddMoments.unit j-OddMoments.unit i) by abel,sectorMoment_neg]
    exact physicalSector_mark m s hm h3
      (Sum.inr (Sum.inr (⟨(j,i),hji⟩,true)))

theorem crossMoment_diff (m : ℕ) (hm : 70≤m) (h3 : ¬3∣modulus m)
    (i : Fin (sectorSize m false)) (j : Fin (sectorSize m true)) :
    fullMoment m (OddMoments.unit (sectorEmbedding m false i)-
      OddMoments.unit (sectorEmbedding m true j))=0 := by
  rw [← extend_unit,← extend_unit,sub_eq_add_neg,← extend_neg]
  change _ = 0
  unfold fullMoment
  rw [physicalDensity_factor,cosine_neg_vec,physicalSector_single m false hm h3,
    physicalSector_single m true hm h3]
  have h := sectorBias_complement m false
  change sectorBias m true = !(sectorBias m false) at h
  rw [h]
  cases sectorBias m false <;> simp [EvenBudget.bias]

theorem crossMoment_sum (m : ℕ) (hm : 70≤m) (h3 : ¬3∣modulus m)
    (i : Fin (sectorSize m false)) (j : Fin (sectorSize m true)) :
    fullMoment m (OddMoments.unit (sectorEmbedding m false i)+
      OddMoments.unit (sectorEmbedding m true j))=0 := by
  rw [← extend_unit,← extend_unit]
  exact physical_cross_single m hm h3 i j

theorem physical_single_target (m : ℕ) (hm : 70≤m) (h3 : ¬3∣modulus m)
    (i : Fin m) :
    fullMoment m (OddMoments.unit i)=pairMoment (positive m i) (center m) := by
  obtain ⟨s,j,rfl⟩ := sector_rep m i
  rw [center_target_sector,← extend_unit,sectorMoment_pull m s hm h3]
  exact physicalSector_single m s hm h3 j

theorem physical_sum_target (m : ℕ) (hm : 70≤m) (h3 : ¬3∣modulus m)
    (i j : Fin m) :
    fullMoment m (OddMoments.unit i+OddMoments.unit j)=
      pairMoment (positive m i) (positive m j) := by
  obtain ⟨s,k,rfl⟩ := sector_rep m i
  obtain ⟨t,l,rfl⟩ := sector_rep m j
  rw [pair_target_sectors]
  cases s <;> cases t
  · simp only [if_pos rfl]
    rw [← extend_unit,← extend_unit,← extend_add,sectorMoment_pull m false hm h3]
    exact sectorMoment_sum m false hm h3 k l
  · simp only [Bool.false_eq_true,if_false]
    exact crossMoment_sum m hm h3 k l
  · simp only [Bool.true_eq_false,if_false]
    rw [add_comm]
    exact crossMoment_sum m hm h3 l k
  · simp only [if_pos rfl]
    rw [← extend_unit,← extend_unit,← extend_add,sectorMoment_pull m true hm h3]
    exact sectorMoment_sum m true hm h3 k l

theorem physical_diff_target (m : ℕ) (hm : 70≤m) (h3 : ¬3∣modulus m)
    (i j : Fin m) (hne : i≠j) :
    fullMoment m (OddMoments.unit i-OddMoments.unit j)=
      pairMoment (positive m i) (positive m j) := by
  obtain ⟨s,k,rfl⟩ := sector_rep m i
  obtain ⟨t,l,rfl⟩ := sector_rep m j
  rw [pair_target_sectors]
  cases s <;> cases t
  · simp only [if_pos rfl]
    have hkl : k≠l := fun h => hne (congrArg (sectorEmbedding m false) h)
    rw [← extend_unit,← extend_unit,← extend_sub,sectorMoment_pull m false hm h3]
    exact sectorMoment_diff m false hm h3 k l hkl
  · simp only [Bool.false_eq_true,if_false]
    exact crossMoment_diff m hm h3 k l
  · simp only [Bool.true_eq_false,if_false]
    rw [show OddMoments.unit (sectorEmbedding m true k)-
      OddMoments.unit (sectorEmbedding m false l)=
      -(OddMoments.unit (sectorEmbedding m false l)-
      OddMoments.unit (sectorEmbedding m true k)) by abel,fullMoment_neg]
    exact crossMoment_diff m hm h3 l k
  · simp only [if_pos rfl]
    have hkl : k≠l := fun h => hne (congrArg (sectorEmbedding m true) h)
    rw [← extend_unit,← extend_unit,← extend_sub,sectorMoment_pull m true hm h3]
    exact sectorMoment_diff m true hm h3 k l hkl

theorem physical_mark_target (m : ℕ) (hm : 70≤m) (h3 : ¬3∣modulus m)
    (x : EvenCorrection.Mark m) :
    EvenMarks.expectation m (physicalDensity m*EvenMarks.moment x)=
      EvenReadout.physicalTarget m x := by
  change fullMoment m (EvenMarks.code x)=EvenReadout.physicalTarget m x
  rcases x with i | (i | ⟨p,b⟩)
  · exact physical_sum_target m hm h3 i i
  · exact physical_single_target m hm h3 i
  · cases b
    · exact physical_sum_target m hm h3 p.val.1 p.val.2
    · exact physical_diff_target m hm h3 p.val.1 p.val.2 (ne_of_lt p.property)

/-- Main large-even sufficiency branch: q=2(m+1)≥142 and 3 does not
divide q. Finite exact time readout is the original EvenReadout theorem. -/
theorem uniform_large_even (m : ℕ) (hm : 70≤m) (h3 : ¬3∣modulus m) :
    Walk.UniformAverageMixing (2*m+1) :=
  EvenReadout.uniform_of_density m (physicalDensity m)
    (fun z => (physicalDensity_pos m hm h3 z).le)
    (physicalDensity_mass m hm h3) (physical_mark_target m hm h3)

end PathUAM.EvenSectorFourier
#print axioms PathUAM.EvenSectorFourier.extend_zero
#print axioms PathUAM.EvenSectorFourier.extend_add
#print axioms PathUAM.EvenSectorFourier.extend_neg
#print axioms PathUAM.EvenSectorFourier.extend_sub
#print axioms PathUAM.EvenSectorFourier.extend_unit
#print axioms PathUAM.EvenSectorFourier.sector_rep
#print axioms PathUAM.EvenSectorFourier.sector_sign
#print axioms PathUAM.EvenSectorFourier.center_sign
#print axioms PathUAM.EvenSectorFourier.pair_target_sectors
#print axioms PathUAM.EvenSectorFourier.center_target_sector
#print axioms PathUAM.EvenSectorFourier.cosine_neg_vec
#print axioms PathUAM.EvenSectorFourier.cosine_zero_vec
#print axioms PathUAM.EvenSectorFourier.fullMoment_neg
#print axioms PathUAM.EvenSectorFourier.sectorMoment_neg
#print axioms PathUAM.EvenSectorFourier.sectorMoment_pull
#print axioms PathUAM.EvenSectorFourier.sectorMoment_sum
#print axioms PathUAM.EvenSectorFourier.sectorMoment_diff
#print axioms PathUAM.EvenSectorFourier.crossMoment_diff
#print axioms PathUAM.EvenSectorFourier.crossMoment_sum
#print axioms PathUAM.EvenSectorFourier.physical_single_target
#print axioms PathUAM.EvenSectorFourier.physical_sum_target
#print axioms PathUAM.EvenSectorFourier.physical_diff_target
#print axioms PathUAM.EvenSectorFourier.physical_mark_target
#print axioms PathUAM.EvenSectorFourier.uniform_large_even
