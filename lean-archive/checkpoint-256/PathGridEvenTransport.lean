import PathUAM.PathGridPathReadout
import PathUAM.PathEvenSpectrum

/-! Preserve the exact Part III physical spectral target while reading it
on a prescribed algebraic grid, with the original support bound. -/
noncomputable section
open MeasureTheory
open scoped BigOperators NNReal
namespace PathUAM.GridPathReadout
open EvenSpectrum EvenParity

private theorem freq_unit (m : ℕ) (i : Fin m) :
    Phase.freq (energy m) (OddMoments.unit i) = energy m i := by
  simp [Phase.freq,OddMoments.unit]

private theorem freq_add (m : ℕ) (u v : Fin m → ℤ) :
    Phase.freq (energy m) (u+v) =
      Phase.freq (energy m) u+Phase.freq (energy m) v := by
  simp [Phase.freq,Pi.add_apply,Int.cast_add,add_mul,Finset.sum_add_distrib]

private theorem freq_sub (m : ℕ) (u v : Fin m → ℤ) :
    Phase.freq (energy m) (u-v) =
      Phase.freq (energy m) u-Phase.freq (energy m) v := by
  simp [Phase.freq,Pi.sub_apply,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]

theorem even_uniform_grid_of_moments {m k : ℕ} (t0 δ : ℝ)
    (j : Fin k → ℕ) (w : Fin k → ℝ≥0) (hk : k≤m*(m+1)+1)
    (hm : ∑ i,w i=1)
    (hy : ∀ x : EvenCorrection.Mark m, ∑ i,(w i:ℝ)*
      Real.cos ((t0+δ*(j i:ℝ))*Phase.freq (energy m) (EvenMarks.code x)) =
        EvenReadout.physicalTarget m x) :
    UniformGridMixing (2*m+1) (m*(m+1)+1) t0 δ := by
  let t : Fin k → ℝ := fun i => t0+δ*(j i:ℝ)
  let L := cosMean k t w
  have h0 : L 0=1 := by
    simpa [L,cosMean] using (show (∑ i,(w i:ℝ))=1 by exact_mod_cast hm)
  have hsingle (i : Fin m) : L (energy m i)=pairMoment (positive m i) (center m) := by
    have h := hy (Sum.inr (Sum.inl i))
    change L (Phase.freq (energy m) (OddMoments.unit i)) =
      pairMoment (positive m i) (center m) at h
    rwa [freq_unit] at h
  have hdouble (i : Fin m) : L (energy m i+energy m i)=pairMoment (positive m i) (positive m i) := by
    have h := hy (Sum.inl i)
    change L (Phase.freq (energy m) (OddMoments.unit i+OddMoments.unit i)) =
      pairMoment (positive m i) (positive m i) at h
    rwa [freq_add,freq_unit] at h
  have hsum (i l : Fin m) (hil : i<l) :
      L (energy m i+energy m l)=pairMoment (positive m i) (positive m l) := by
    have h := hy (Sum.inr (Sum.inr (⟨(i,l),hil⟩,false)))
    change L (Phase.freq (energy m) (OddMoments.unit i+OddMoments.unit l)) =
      pairMoment (positive m i) (positive m l) at h
    simpa only [freq_add,freq_unit] using h
  have hdiff (i l : Fin m) (hil : i<l) :
      L (energy m i-energy m l)=pairMoment (positive m i) (positive m l) := by
    have h := hy (Sum.inr (Sum.inr (⟨(i,l),hil⟩,true)))
    change L (Phase.freq (energy m) (OddMoments.unit i-OddMoments.unit l)) =
      pairMoment (positive m i) (positive m l) at h
    simpa only [freq_sub,freq_unit] using h
  have hs (i l : Fin m) : L (energy m i+energy m l)=pairMoment (positive m i) (positive m l) := by
    rcases lt_trichotomy i l with h|rfl|h
    · exact hsum i l h
    · exact hdouble i
    · rw [add_comm,pair_symm]
      exact hsum l i h
  have hp (i l : Fin m) (h : i≠l) : positive m i≠positive m l :=
    fun e => h (Fin.ext (congrArg Fin.val e))
  have hd (i l : Fin m) : L (energy m i-energy m l)=
      Spectrum.targetGram (positive m i) (positive m l) := by
    rcases lt_trichotomy i l with h|rfl|h
    · rw [gram_off _ _ (hp i l h.ne)]
      exact hdiff i l h
    · rw [sub_self,h0,gram_diag]
    · rw [gram_off _ _ (hp i l h.ne.symm),pair_symm]
      have he : L (energy m i-energy m l)=L (energy m l-energy m i) := by
        change cosMean k t w (energy m i-energy m l) = cosMean k t w (energy m l-energy m i)
        rw [← cosMean_neg k t w (energy m i-energy m l),neg_sub]
      exact he.trans (hdiff l i h)
  apply grid_of_gap_moments t0 δ j w hk hm
  exact gap_moments_of_positive_moments m k t w hm hd hs hsingle

theorem even_uniform_grid_of_sector_spec (m : ℕ)
    (hspec : EvenSectorFourier.SectorSpec m)
    (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0) :
    UniformGridMixing (2*m+1) (m*(m+1)+1) t0 δ := by
  obtain ⟨k,j,w,hk,hm,hy⟩ := even_sector_grid_moments m hspec t0 δ hδ hd
  exact even_uniform_grid_of_moments t0 δ j w hk hm hy

theorem even_uniform_grid_large (m : ℕ) (hm : 70≤m)
    (h3 : ¬3∣EvenParity.modulus m)
    (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0) :
    UniformGridMixing (2*m+1) (m*(m+1)+1) t0 δ :=
  even_uniform_grid_of_sector_spec m (EvenSectorFourier.sector_spec_large m hm h3) t0 δ hδ hd

theorem even_uniform_grid_relation_free (m : ℕ) (hm : 4≤m)
    (hfree : ∀ c : Fin m → ℤ, OddMoments.weight c≤10 →
      Phase.freq (energy m) c=0 → c=0)
    (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0) :
    UniformGridMixing (2*m+1) (m*(m+1)+1) t0 δ :=
  even_uniform_grid_of_sector_spec m
    (EvenSectorFourier.sector_spec_of_free m hm hfree) t0 δ hδ hd

end PathUAM.GridPathReadout
#print axioms PathUAM.GridPathReadout.even_uniform_grid_of_moments
#print axioms PathUAM.GridPathReadout.even_uniform_grid_of_sector_spec
#print axioms PathUAM.GridPathReadout.even_uniform_grid_large
#print axioms PathUAM.GridPathReadout.even_uniform_grid_relation_free
