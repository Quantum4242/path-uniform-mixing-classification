import PathUAM.PathGridWeighted
import PathUAM.PathGridSpectrum
import PathUAM.PathEvenPhysicalTarget
import PathUAM.PathZZZZOddReadout

/-! Physical grid readout interfaces. The target is an actual finite
mixture of path transition probabilities at prescribed grid times,
not merely a continuous phase moment or an unrestricted time law. -/
noncomputable section
open MeasureTheory
open scoped BigOperators NNReal
namespace PathUAM.GridPathReadout

def UniformGridMixing (N B : ℕ) (t0 δ : ℝ) : Prop :=
  ∃ (k : ℕ) (j : Fin k → ℕ) (w : Fin k → ℝ≥0),
    k ≤ B ∧ (∑ i,w i)=1 ∧
    ∀ x y : Fin N, ∑ i,(w i:ℝ)*Walk.mixing N (t0+δ*(j i:ℝ)) x y=1/(N:ℝ)

theorem grid_implies_uniform {N B : ℕ} {t0 δ : ℝ}
    (h : UniformGridMixing N B t0 δ) : Walk.UniformAverageMixing N := by
  obtain ⟨k,j,w,_,hm,hg⟩ := h
  exact Walk.of_finite_readout N k (fun i => t0+δ*(j i:ℝ)) w hm hg

theorem grid_of_gap_moments {N B k : ℕ} (t0 δ : ℝ)
    (j : Fin k → ℕ) (w : Fin k → ℝ≥0) (hk : k≤B)
    (hm : ∑ i,w i=1)
    (hg : ∀ r s : Fin N, ∑ i,(w i:ℝ)*
      Real.cos ((t0+δ*(j i:ℝ))*(Spectrum.value r-Spectrum.value s)) =
      Spectrum.targetGram r s) : UniformGridMixing N B t0 δ := by
  refine ⟨k,j,w,hk,hm,?_⟩
  intro x y
  rw [← Spectrum.target_uniform x y]
  simp_rw [Spectrum.mixing_expansion,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro s _
  rw [← hg,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  ring

theorem cosine_on_flow {m : ℕ} (a : Fin m → ℝ) (v : Fin m → ℤ) (t : ℝ) :
    Phase.cosine a v (Phase.flow a t) = Real.cos (t * Phase.freq a v) := by
  change ((Phase.char v (fun i => Circle.exp (t*a i))) : ℂ).re = _
  rw [Phase.on_flow]
  exact Complex.exp_ofReal_mul_I_re _

theorem cosine_grid {m : ℕ} {ι : Type*} [Fintype ι]
    (a : Fin m → ℝ) (ha : ∀ i, IsAlgebraic ℤ (a i))
    (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0)
    (c : ι → Fin m → ℤ) (y : ι → ℝ) (ρ : C(Phase.group a, ℝ))
    (hp : ∀ z, 0<ρ z) (hm : (∫ z,ρ z ∂Phase.law a)=1)
    (hy : ∀ x, (∫ z,ρ z*Phase.cosine a (c x) z ∂Phase.law a)=y x) :
    ∃ (k : ℕ) (j : Fin k → ℕ) (w : Fin k → ℝ≥0),
      k≤Fintype.card ι+1 ∧ (∑ i,w i)=1 ∧
      ∀ x, ∑ i,(w i:ℝ)*Real.cos ((t0+δ*(j i:ℝ))*Phase.freq a (c x))=y x := by
  classical
  let f (z : Phase.group a) (x : ι) := Phase.cosine a (c x) z
  have hf : Continuous f := continuous_pi fun x => by
    change Continuous (fun z : Phase.group a => ((Phase.char (c x) z.val):ℂ).re)
    exact Complex.continuous_re.comp (GridCharacters.monomial a (c x)).continuous
  obtain ⟨k,j,p,hk,hpos,hs,he⟩ :=
    GridWeighted.weighted_grid a ha δ t0 hδ hd ρ hp hm f hf
  have hi : Integrable (fun z => ρ z • f z) (Phase.law a) :=
    (ρ.continuous.smul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let w (i : Fin k) : ℝ≥0 := ⟨p i,(hpos i).le⟩
  refine ⟨k,j,w,hk,?_,?_⟩
  · apply NNReal.eq
    push_cast
    exact hs
  · intro x
    have hcoord := congrArg (fun v : ι → ℝ => v x) he
    have hproj :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) x).integral_comp_comm hi
    have hreal : (∑ i,p i * f (Phase.flow a (t0+δ*(j i:ℝ))) x) =
        ∫ z, ρ z * f z x ∂Phase.law a := by
      exact (show _ = (∫ z,ρ z • f z ∂Phase.law a) x by
        simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hcoord).trans
        (by simpa only [ContinuousLinearMap.proj_apply,Pi.smul_apply,smul_eq_mul] using hproj.symm)
    change (∑ i,p i * Real.cos ((t0+δ*(j i:ℝ))*Phase.freq a (c x)))=y x
    simpa only [f,cosine_on_flow] using hreal.trans (hy x)

theorem odd_grid_moments (m : ℕ) (t0 δ : ℝ)
    (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0)
    (ρ : C(OddMoments.H m,ℝ)) (y : OddMoments.Target m → ℝ)
    (hp : ∀ z,0<ρ z) (hm : OddMoments.expectation m ρ=1)
    (hy : ∀ x,OddMoments.expectation m (ρ*OddMoments.moment x)=y x) :
    ∃ (k : ℕ) (j : Fin k → ℕ) (w : Fin k → ℝ≥0),
      k≤m^2+1 ∧ (∑ i,w i)=1 ∧
      ∀ x,∑ i,(w i:ℝ)*Real.cos ((t0+δ*(j i:ℝ))*
        Phase.freq (OddMoments.energy m) (OddMoments.code x))=y x := by
  have h := cosine_grid (OddMoments.energy m) (GridSpectrum.odd_energy_algebraic m)
    t0 δ hδ hd OddMoments.code y ρ hp hm hy
  rw [ReadoutBounds.odd_mark_card] at h
  exact h

theorem even_energy_algebraic (m : ℕ) (i : Fin m) :
    IsAlgebraic ℤ (EvenSpectrum.energy m i) := by
  exact GridSpectrum.spectrum_value_algebraic (EvenSpectrum.positive m i)

theorem even_grid_moments (m : ℕ) (t0 δ : ℝ)
    (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0)
    (ρ : C(EvenMarks.H m,ℝ)) (y : EvenCorrection.Mark m → ℝ)
    (hp : ∀ z,0<ρ z) (hm : EvenMarks.expectation m ρ=1)
    (hy : ∀ x,EvenMarks.expectation m (ρ*EvenMarks.moment x)=y x) :
    ∃ (k : ℕ) (j : Fin k → ℕ) (w : Fin k → ℝ≥0),
      k≤m*(m+1)+1 ∧ (∑ i,w i)=1 ∧
      ∀ x,∑ i,(w i:ℝ)*Real.cos ((t0+δ*(j i:ℝ))*
        Phase.freq (EvenSpectrum.energy m) (EvenMarks.code x))=y x := by
  have h := cosine_grid (EvenSpectrum.energy m) (even_energy_algebraic m)
    t0 δ hδ hd EvenMarks.code y ρ hp hm hy
  rw [ReadoutBounds.even_mark_card] at h
  exact h

theorem even_sector_grid_moments (m : ℕ) (hspec : EvenSectorFourier.SectorSpec m)
    (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0) :
    ∃ (k : ℕ) (j : Fin k → ℕ) (w : Fin k → ℝ≥0),
      k≤m*(m+1)+1 ∧ (∑ i,w i)=1 ∧
      ∀ x,∑ i,(w i:ℝ)*Real.cos ((t0+δ*(j i:ℝ))*
        Phase.freq (EvenSpectrum.energy m) (EvenMarks.code x))=
          EvenReadout.physicalTarget m x := by
  have hp (z : EvenMarks.H m) : 0<EvenSectorFourier.physicalDensity m z :=
    EvenSectorFourier.productDensity_pos m _ _ (hspec.pos false) (hspec.pos true) z
  have hmass : EvenMarks.expectation m (EvenSectorFourier.physicalDensity m)=1 :=
    EvenSectorFourier.productDensity_mass m _ _
      (EvenSectorFourier.physicalSector_fourier m false)
      (EvenSectorFourier.physicalSector_fourier m true) (hspec.mass false) (hspec.mass true)
  exact even_grid_moments m t0 δ hδ hd _ _ hp hmass
    (EvenSectorFourier.physical_mark_target m hspec)

end PathUAM.GridPathReadout
#print axioms PathUAM.GridPathReadout.grid_implies_uniform
#print axioms PathUAM.GridPathReadout.grid_of_gap_moments
#print axioms PathUAM.GridPathReadout.cosine_on_flow
#print axioms PathUAM.GridPathReadout.cosine_grid
#print axioms PathUAM.GridPathReadout.odd_grid_moments
#print axioms PathUAM.GridPathReadout.even_energy_algebraic
#print axioms PathUAM.GridPathReadout.even_grid_moments
#print axioms PathUAM.GridPathReadout.even_sector_grid_moments
