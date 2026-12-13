import PathUAM.PathEvenPhysicalTarget

/-! DP III §6: reduce each finite exceptional sector to a complete
radius-ten relation list and one exact finite arithmetic inequality.
This file is a bridge, not a certificate for the thirteen moduli. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenSectorFourier
open EvenParity EvenGlobalCover EvenFourier

variable {n : ℕ}

def finiteRead (b : Bool) (R : Finset (Vec n)) (v : Vec n) : ℝ :=
  ∑ c∈R, trialRead b freeHit (v-c)

theorem finiteRead_actual (a : Fin n → ℝ) (b : Bool) (R : Finset (Vec n))
    (hR : ∀ u : Vec n, OddMoments.weight u≤10 → (Phase.freq a u=0 ↔ u∈R))
    (v : Vec n) (hv : OddMoments.weight v≤2) :
    expectation a (trial a b*mode a v)=finiteRead b R v := by
  rw [exact_trial_moment]
  exact trial_relation_sum a b R hR v hv

theorem finiteRead_mass (a : Fin n → ℝ) (b : Bool) (R : Finset (Vec n))
    (hR : ∀ u : Vec n, OddMoments.weight u≤10 → (Phase.freq a u=0 ↔ u∈R)) :
    expectation a (trial a b)=finiteRead b R 0 := by
  have h := finiteRead_actual a b R hR (0 : Vec n) (by simp [OddMoments.weight])
  rwa [mode_zero,mul_one] at h

def finiteGap (b : Bool) (N : ℝ) (R : Finset (Vec n)) : ℝ :=
  let T := EvenCorrection.normalizer b n N
  T-finiteRead b R 0-
    2*∑ x : EvenCorrection.Mark n,
      |T*EvenCorrection.target b n N x-finiteRead b R (EvenMarks.code x)|

/-- A complete list and an exact positive gap suffice; no independence
approximation or assumption about the unenumerated long relations. -/
theorem sector_spec_of_finite_relations (m : ℕ) (hm : 4≤m)
    (h3 : ¬3∣modulus m) (R : (s : Bool) → Finset (Vec (sectorSize m s)))
    (hR : ∀ (s : Bool) (u : Vec (sectorSize m s)), OddMoments.weight u≤10 →
      (Phase.freq (sectorEnergy m s) u=0 ↔ u∈R s))
    (hg : ∀ s : Bool,0<finiteGap (sectorBias m s) (2*(m:ℝ)+1) (R s)) :
    SectorSpec m := by
  apply sector_spec_of_exact_gap m hm h3
  intro s
  dsimp only
  have h0 := finiteRead_mass (sectorEnergy m s) (sectorBias m s) (R s) (hR s)
  have hx (x : EvenCorrection.Mark (sectorSize m s)) :=
    finiteRead_actual (sectorEnergy m s) (sectorBias m s) (R s) (hR s)
      (EvenMarks.code x) (EvenMarks.code_weight x)
  rw [h0]
  simp_rw [hx]
  have h := hg s
  unfold finiteGap at h
  dsimp only at h
  linarith only [h]

theorem uniform_even_of_finite_relations (m : ℕ) (hm : 4≤m)
    (h3 : ¬3∣modulus m) (R : (s : Bool) → Finset (Vec (sectorSize m s)))
    (hR : ∀ (s : Bool) (u : Vec (sectorSize m s)), OddMoments.weight u≤10 →
      (Phase.freq (sectorEnergy m s) u=0 ↔ u∈R s))
    (hg : ∀ s : Bool,0<finiteGap (sectorBias m s) (2*(m:ℝ)+1) (R s)) :
    Walk.UniformAverageMixing (2*m+1) :=
  uniform_of_sector_spec m (sector_spec_of_finite_relations m hm h3 R hR hg)

end PathUAM.EvenSectorFourier
#print axioms PathUAM.EvenSectorFourier.finiteRead_actual
#print axioms PathUAM.EvenSectorFourier.finiteRead_mass
#print axioms PathUAM.EvenSectorFourier.sector_spec_of_finite_relations
#print axioms PathUAM.EvenSectorFourier.uniform_even_of_finite_relations
