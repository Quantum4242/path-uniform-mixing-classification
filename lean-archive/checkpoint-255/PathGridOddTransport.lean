import PathUAM.PathGridPathReadout
import PathUAM.PathZZZZZSpectrumReadout

/-! The odd physical readout uses the original verified spectral transport,
with its gap-moment conclusion retained before the final existential law. -/
noncomputable section
open MeasureTheory
open scoped BigOperators NNReal
namespace PathUAM.GridPathReadout

theorem odd_uniform_grid_of_moments {m k : ℕ} (t0 δ : ℝ)
    (j : Fin k → ℕ) (w : Fin k → ℝ≥0) (hk : k≤m^2+1)
    (hm : ∑ i,w i=1)
    (hy : ∀ x : OddMoments.Target m, ∑ i,(w i:ℝ)*
      Real.cos ((t0+δ*(j i:ℝ))*Phase.freq (OddMoments.energy m) (OddMoments.code x)) =
        OddMoments.pathTarget m x) :
    UniformGridMixing (2*m) (m^2+1) t0 δ := by
  apply grid_of_gap_moments t0 δ j w hk hm
  exact OddSpectrum.gap_moments_of_odd_moments k (fun i => t0+δ*(j i:ℝ)) w hm hy

theorem odd_uniform_grid_of_density (m : ℕ) (t0 δ : ℝ)
    (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0)
    (ρ : C(OddMoments.H m,ℝ)) (hp : ∀ z,0<ρ z)
    (hm : OddMoments.expectation m ρ=1)
    (hy : ∀ x,OddMoments.expectation m (ρ*OddMoments.moment x)=OddMoments.pathTarget m x) :
    UniformGridMixing (2*m) (m^2+1) t0 δ := by
  obtain ⟨k,j,w,hk,hw,hg⟩ := odd_grid_moments m t0 δ hδ hd ρ _ hp hm hy
  exact odd_uniform_grid_of_moments t0 δ j w hk hw hg

theorem odd_uniform_grid_of_correction (m : ℕ) (h3 : ¬3∣2*m+1)
    (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0)
    (F : C(OddMoments.H m,ℝ)) (T : ℝ) (hT : 0<T)
    (hF : ∀ z,0≤F z)
    (gap : 2*∑ x,|T*OddMoments.pathTarget m x-
      OddMoments.expectation m (F*OddMoments.moment x)| <
      T-OddMoments.expectation m F) :
    UniformGridMixing (2*m) (m^2+1) t0 δ := by
  classical
  let L := OddMoments.expectation m
  let ρ := Correction.density L F OddMoments.moment T (OddMoments.pathTarget m)
  obtain ⟨hz,ho⟩ := OddMoments.target_orthogonality m h3
  have h1 : L 1=1 := by simp [L,OddMoments.expectation]
  have hm : L ρ=1 := Correction.density_mass L F OddMoments.moment T _ hT h1 hz
  have hy (x : OddMoments.Target m) : L (ρ*OddMoments.moment x)=OddMoments.pathTarget m x :=
    Correction.density_moment L F OddMoments.moment T _ hT hz ho x
  have hp (z : OddMoments.H m) : 0<ρ z := by
    apply Correction.density_positive L (ContinuousMap.evalCLM ℝ z).toLinearMap F
      OddMoments.moment T (OddMoments.pathTarget m) hT rfl (hF z) _ gap
    intro x
    exact (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _)
  exact odd_uniform_grid_of_density m t0 δ hδ hd ρ hp hm hy

theorem odd_uniform_grid_of_trial_budget (m : ℕ) (h3 : ¬3∣2*m+1)
    (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0)
    (T : ℝ) (hT : 0<T)
    (gap : 2*∑ x,|T*OddMoments.pathTarget m x-OddMoments.trialCoeff m (OddMoments.code x)| <
      T-OddMoments.trialCoeff m 0) :
    UniformGridMixing (2*m) (m^2+1) t0 δ := by
  have h0 : @OddMoments.mode m 0=1 := by
    ext z
    change ((Phase.char 0 z.val : Circle):ℂ).re=1
    simp [Phase.char]
  have mass := OddMoments.trial_moment (m := m) 0
  rw [h0,mul_one] at mass
  apply odd_uniform_grid_of_correction m h3 t0 δ hδ hd (OddMoments.trial m) T hT
    (fun z => sq_nonneg _)
  change 2*∑ x,|T*OddMoments.pathTarget m x-
    OddMoments.expectation m (OddMoments.trial m*OddMoments.mode (OddMoments.code x))| < _
  simpa only [OddMoments.trial_moment,mass] using gap

end PathUAM.GridPathReadout
#print axioms PathUAM.GridPathReadout.odd_uniform_grid_of_moments
#print axioms PathUAM.GridPathReadout.odd_uniform_grid_of_density
#print axioms PathUAM.GridPathReadout.odd_uniform_grid_of_correction
#print axioms PathUAM.GridPathReadout.odd_uniform_grid_of_trial_budget
