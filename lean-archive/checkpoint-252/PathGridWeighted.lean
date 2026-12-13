import PathUAM.PathGridDensity

/-! Apply the prescribed-grid quadrature directly to the strictly positive
density measure, rather than adding the density as an extra coordinate.
This retains the exact manuscript support bound. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace PathUAM.GridWeighted
variable {m : ℕ} (a : Fin m → ℝ)

def weightedLaw (ρ : C(Phase.group a, ℝ)) : Measure (Phase.group a) :=
  (Phase.law a).withDensity (fun z => ENNReal.ofReal (ρ z))

theorem weighted_probability (ρ : C(Phase.group a, ℝ))
    (hp : ∀ z, 0 < ρ z) (hm : (∫ z, ρ z ∂Phase.law a) = 1) :
    IsProbabilityMeasure (weightedLaw a ρ) := by
  constructor
  have hi := ρ.continuous.integrable_of_hasCompactSupport
    (μ := Phase.law a) (HasCompactSupport.of_compactSpace _)
  rw [weightedLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun z => (hp z).le), hm] <;> norm_num

theorem weighted_open_pos (ρ : C(Phase.group a, ℝ))
    (hp : ∀ z, 0 < ρ z) : (weightedLaw a ρ).IsOpenPosMeasure := by
  haveI : (Phase.law a).IsOpenPosMeasure := by unfold Phase.law; infer_instance
  have hac : Phase.law a ≪ weightedLaw a ρ := by
    unfold weightedLaw
    exact withDensity_absolutelyContinuous'
      (ENNReal.continuous_ofReal.comp ρ.continuous).measurable.aemeasurable
      (Filter.Eventually.of_forall fun z => ne_of_gt (ENNReal.ofReal_pos.mpr (hp z)))
  exact hac.isOpenPosMeasure

theorem weighted_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : C(Phase.group a, ℝ)) (hp : ∀ z, 0 < ρ z) (f : Phase.group a → E) :
    (∫ z, f z ∂weightedLaw a ρ) = ∫ z, ρ z • f z ∂Phase.law a := by
  unfold weightedLaw
  rw [integral_withDensity_eq_integral_toReal_smul
    (ENNReal.continuous_ofReal.comp ρ.continuous).measurable
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f]
  have hr (z : Phase.group a) : (ENNReal.ofReal (ρ z)).toReal = ρ z :=
    ENNReal.toReal_ofReal (hp z).le
  simp_rw [hr]

theorem weighted_grid {ι : Type*} [Fintype ι]
    (ha : ∀ i, IsAlgebraic ℤ (a i)) (δ t0 : ℝ)
    (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0)
    (ρ : C(Phase.group a, ℝ)) (hp : ∀ z, 0 < ρ z)
    (hm : (∫ z, ρ z ∂Phase.law a) = 1)
    (f : Phase.group a → (ι → ℝ)) (hf : Continuous f) :
    ∃ (k : ℕ) (j : Fin k → ℕ) (w : Fin k → ℝ),
      k ≤ Fintype.card ι+1 ∧ (∀ i, 0<w i) ∧ ∑ i,w i=1 ∧
      ∑ i,w i • f (Phase.flow a (t0+δ*(j i:ℝ))) =
        ∫ z, ρ z • f z ∂Phase.law a := by
  letI := weighted_probability a ρ hp hm
  letI := weighted_open_pos a ρ hp
  obtain ⟨k,j,w,hk,hw,hs,he⟩ :=
    GridDensity.algebraic_grid_moments a δ ha hδ hd t0 (weightedLaw a ρ) f hf
  exact ⟨k,j,w,hk,hw,hs,he.trans (weighted_integral a ρ hp f)⟩

end PathUAM.GridWeighted
#print axioms PathUAM.GridWeighted.weighted_probability
#print axioms PathUAM.GridWeighted.weighted_open_pos
#print axioms PathUAM.GridWeighted.weighted_integral
#print axioms PathUAM.GridWeighted.weighted_grid
