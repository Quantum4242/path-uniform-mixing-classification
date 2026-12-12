import PathUAM.PathEvenWeightedMoments
import PathUAM.PathEvenReadout

/-! DP III §§2–5. Use the existing actual trial and correction definitions.
The original trial_eq and the existing uniform_of_density readout are
reused; this file introduces no replacement polynomial or phase law.
Candidate source pending compilation. -/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace PathUAM.EvenSectorFourier
open EvenGlobalCover EvenParity

variable {n : ℕ}

theorem trial_eq_paperTrial (a : Fin n → ℝ) (b : Bool) (z : Phase.group a) :
    EvenFourier.trial a b z=paperTrial a b z := by
  rw [EvenFourier.trial_eq]
  simp only [paperTrial,EvenFourier.factor,EvenFourier.offset,EvenFourier.shift,
    ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,
    ContinuousMap.sum_apply,smul_eq_mul,if_true,if_false,zero_mul,zero_add,mul_one,
    EvenBudget.bias,EvenFourier.mode]
  cases b <;> simp <;> ring

theorem hasFourier_actualTrial (a : Fin n → ℝ) (b : Bool) :
    HasFourier a (fun z => (EvenFourier.trial a b z:ℂ)) := by
  simpa only [trial_eq_paperTrial] using hasFourier_paperTrial a b

theorem actualTrial_inv (a : Fin n → ℝ) (b : Bool) (z : Phase.group a) :
    EvenFourier.trial a b z⁻¹=EvenFourier.trial a b z := by
  simp only [trial_eq_paperTrial,paperTrial,cosine_inv]

theorem corrected_apply (a : Fin n → ℝ) (b : Bool) (N : ℝ)
    (z : Phase.group a) :
    let T := EvenCorrection.normalizer b n N
    corrected a b N z =
      T⁻¹*(EvenFourier.trial a b z+
        (T-EvenFourier.expectation a (EvenFourier.trial a b))+
        ∑ x : EvenCorrection.Mark n,
          (2*(T*EvenCorrection.target b n N x-
            EvenFourier.expectation a (EvenFourier.trial a b*
              EvenFourier.mode a (EvenMarks.code x))))*
            Phase.cosine a (EvenMarks.code x) z) := by
  classical
  simp only [corrected,Correction.density,Correction.numerator,
    ContinuousMap.smul_apply,ContinuousMap.add_apply,ContinuousMap.one_apply,
    ContinuousMap.sum_apply,smul_eq_mul,mul_one]
  rfl

theorem hasFourier_corrected (a : Fin n → ℝ) (b : Bool) (N : ℝ) :
    HasFourier a (fun z => (corrected a b N z:ℂ)) := by
  let T := EvenCorrection.normalizer b n N
  have h := hasFourier_corrected_formula a (fun z => EvenFourier.trial a b z)
    (fun x : EvenCorrection.Mark n => EvenMarks.code x) T⁻¹
    (T-EvenFourier.expectation a (EvenFourier.trial a b))
    (fun x => 2*(T*EvenCorrection.target b n N x-
      EvenFourier.expectation a (EvenFourier.trial a b*EvenFourier.mode a (EvenMarks.code x))))
    (hasFourier_actualTrial a b)
  simpa only [corrected_apply] using h

theorem corrected_inv (a : Fin n → ℝ) (b : Bool) (N : ℝ) (z : Phase.group a) :
    corrected a b N z⁻¹=corrected a b N z := by
  simp only [corrected_apply,actualTrial_inv,cosine_inv]

/-- The actual corrected physical sector law, using the separate index
parity and bias from CP214. -/
def physicalSector (m : ℕ) (s : Bool) : C(Phase.group (sectorEnergy m s),ℝ) :=
  corrected (sectorEnergy m s) (sectorBias m s) (2*(m:ℝ)+1)

theorem physicalSector_mass (m : ℕ) (s : Bool) (hm : 70≤m) (h3 : ¬3∣modulus m) :
    (∫ z, physicalSector m s z ∂Phase.law (sectorEnergy m s))=1 :=
  (physical_sector_corrected m s hm h3).1

theorem physicalSector_mark (m : ℕ) (s : Bool) (hm : 70≤m) (h3 : ¬3∣modulus m)
    (x : EvenCorrection.Mark (sectorSize m s)) :
    (∫ z, physicalSector m s z*Phase.cosine (sectorEnergy m s) (EvenMarks.code x) z
      ∂Phase.law (sectorEnergy m s)) =
      EvenCorrection.target (sectorBias m s) (sectorSize m s) (2*(m:ℝ)+1) x :=
  (physical_sector_corrected m s hm h3).2.1 x

theorem physicalSector_pos (m : ℕ) (s : Bool) (hm : 70≤m) (h3 : ¬3∣modulus m)
    (z : Phase.group (sectorEnergy m s)) :
    0<physicalSector m s z :=
  (physical_sector_corrected m s hm h3).2.2 z

theorem physicalSector_fourier (m : ℕ) (s : Bool) :
    HasFourier (sectorEnergy m s) (fun z => (physicalSector m s z:ℂ)) :=
  hasFourier_corrected _ _ _

theorem physicalSector_inv (m : ℕ) (s : Bool) (z : Phase.group (sectorEnergy m s)) :
    physicalSector m s z⁻¹=physicalSector m s z :=
  corrected_inv _ _ _ _

/-- One actual full phase density, not a pair of unrelated time laws. -/
def physicalDensity (m : ℕ) : C(EvenMarks.H m,ℝ) where
  toFun := productDensity m (physicalSector m false) (physicalSector m true)
  continuous_toFun := productDensity_continuous m _ _
    (physicalSector m false).continuous (physicalSector m true).continuous

theorem physicalDensity_pos (m : ℕ) (hm : 70≤m) (h3 : ¬3∣modulus m)
    (z : EvenMarks.H m) : 0<physicalDensity m z :=
  productDensity_pos m _ _ (physicalSector_pos m false hm h3)
    (physicalSector_pos m true hm h3) z

theorem physicalDensity_mass (m : ℕ) (hm : 70≤m) (h3 : ¬3∣modulus m) :
    EvenMarks.expectation m (physicalDensity m)=1 :=
  productDensity_mass m _ _ (physicalSector_fourier m false) (physicalSector_fourier m true)
    (physicalSector_mass m false hm h3) (physicalSector_mass m true hm h3)

theorem physicalDensity_factor (m : ℕ)
    (u : Fin (sectorSize m false) → ℤ) (v : Fin (sectorSize m true) → ℤ) :
    (∫ z, physicalDensity m z*
      Phase.cosine (energy m)
        (extend (sectorEmbedding m false) u+extend (sectorEmbedding m true) v) z
        ∂Phase.law (energy m)) =
      (∫ z, physicalSector m false z*Phase.cosine (sectorEnergy m false) u z
        ∂Phase.law (sectorEnergy m false)) *
      (∫ z, physicalSector m true z*Phase.cosine (sectorEnergy m true) v z
        ∂Phase.law (sectorEnergy m true)) :=
  productDensity_cosine m _ _ (physicalSector_fourier m false) (physicalSector_fourier m true)
    (physicalSector m false).continuous (physicalSector m true).continuous
    (physicalSector_inv m false) (physicalSector_inv m true) u v

theorem physicalSector_single (m : ℕ) (s : Bool) (hm : 70≤m) (h3 : ¬3∣modulus m)
    (i : Fin (sectorSize m s)) :
    (∫ z, physicalSector m s z*Phase.cosine (sectorEnergy m s) (OddMoments.unit i) z
      ∂Phase.law (sectorEnergy m s)) =
      -EvenBudget.bias (sectorBias m s)/(2*(m:ℝ)+1) :=
  physicalSector_mark m s hm h3 (Sum.inr (Sum.inl i))

/-- Both signed cross-sector singleton moments vanish, since exactly
one of the physical parity sectors has bias zero. -/
theorem physical_cross_single (m : ℕ) (hm : 70≤m) (h3 : ¬3∣modulus m)
    (i : Fin (sectorSize m false)) (j : Fin (sectorSize m true)) :
    (∫ z, physicalDensity m z*
      Phase.cosine (energy m)
        (extend (sectorEmbedding m false) (OddMoments.unit i)+
         extend (sectorEmbedding m true) (OddMoments.unit j)) z
        ∂Phase.law (energy m))=0 := by
  rw [physicalDensity_factor,physicalSector_single m false hm h3,
    physicalSector_single m true hm h3]
  have h := sectorBias_complement m false
  change sectorBias m true = !(sectorBias m false) at h
  rw [h]
  cases sectorBias m false <;> simp [EvenBudget.bias]

end PathUAM.EvenSectorFourier
#print axioms PathUAM.EvenSectorFourier.trial_eq_paperTrial
#print axioms PathUAM.EvenSectorFourier.hasFourier_actualTrial
#print axioms PathUAM.EvenSectorFourier.actualTrial_inv
#print axioms PathUAM.EvenSectorFourier.corrected_apply
#print axioms PathUAM.EvenSectorFourier.hasFourier_corrected
#print axioms PathUAM.EvenSectorFourier.corrected_inv
#print axioms PathUAM.EvenSectorFourier.physicalSector_mass
#print axioms PathUAM.EvenSectorFourier.physicalSector_mark
#print axioms PathUAM.EvenSectorFourier.physicalSector_pos
#print axioms PathUAM.EvenSectorFourier.physicalSector_fourier
#print axioms PathUAM.EvenSectorFourier.physicalSector_inv
#print axioms PathUAM.EvenSectorFourier.physicalDensity_pos
#print axioms PathUAM.EvenSectorFourier.physicalDensity_mass
#print axioms PathUAM.EvenSectorFourier.physicalDensity_factor
#print axioms PathUAM.EvenSectorFourier.physicalSector_single
#print axioms PathUAM.EvenSectorFourier.physical_cross_single
