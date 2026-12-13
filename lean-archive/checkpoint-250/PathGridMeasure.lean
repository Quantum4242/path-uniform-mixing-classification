import PathUAM.PathGridCharacters
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Uniqueness of phase measures from integer characters, using the
certified dense character span. This is the measure-separation bridge
for the closed cyclic subgroup argument in the final readout proof. -/
noncomputable section
open MeasureTheory Set
namespace PathUAM.GridMeasure
variable {m : ℕ} (a : Fin m → ℝ)

private theorem integrable_continuous (μ : Measure (Phase.group a))
    [IsProbabilityMeasure μ] (f : C(Phase.group a, ℂ)) : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def integralMap (μ : Measure (Phase.group a)) [IsProbabilityMeasure μ] :
    C(Phase.group a, ℂ) →L[ℂ] ℂ :=
  ({ toFun := fun f => ∫ x, f x ∂μ
     map_add' := fun f g => by
       exact integral_add (integrable_continuous a μ f) (integrable_continuous a μ g)
     map_smul' := fun c f => by
       exact integral_smul c f } : C(Phase.group a, ℂ) →ₗ[ℂ] ℂ).mkContinuous 1 (by
    intro f
    change ‖∫ x, f x ∂μ‖ ≤ 1 * ‖f‖
    simpa [measureReal_def] using
      (norm_integral_le_of_norm_le_const (μ := μ)
        (Filter.Eventually.of_forall fun x => f.norm_coe_le_norm x)))

theorem integral_eq_of_characters
    (μ ν : Measure (Phase.group a)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ v : Fin m → ℤ,
      (∫ x, GridCharacters.monomial a v x ∂μ) =
      (∫ x, GridCharacters.monomial a v x ∂ν))
    (f : C(Phase.group a, ℂ)) :
    (∫ x, f x ∂μ) = ∫ x, f x ∂ν := by
  let D := integralMap a μ - integralMap a ν
  let S := Submodule.span ℂ (range (GridCharacters.monomial a))
  have hs : S ≤ LinearMap.ker D.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    change (∫ x, GridCharacters.monomial a v x ∂μ) -
      (∫ x, GridCharacters.monomial a v x ∂ν) = 0
    exact sub_eq_zero.mpr (h v)
  have hc : IsClosed ((LinearMap.ker D.toLinearMap : Submodule ℂ _) : Set _) :=
    isClosed_eq D.continuous continuous_const
  have htop : S.topologicalClosure = ⊤ := GridCharacters.span_dense a
  have hf : f ∈ S.topologicalClosure := by rw [htop]; trivial
  have hz := S.topologicalClosure_minimal hs hc hf
  change (∫ x, f x ∂μ) - (∫ x, f x ∂ν) = 0 at hz
  exact sub_eq_zero.mp hz

theorem measure_eq_of_characters
    (μ ν : Measure (Phase.group a)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ v : Fin m → ℤ,
      (∫ x, GridCharacters.monomial a v x ∂μ) =
      (∫ x, GridCharacters.monomial a v x ∂ν)) : μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g : C(Phase.group a, ℂ) :=
    ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have he := integral_eq_of_characters a μ ν h g
  change (∫ x, (f x : ℂ) ∂μ) = ∫ x, (f x : ℂ) ∂ν at he
  rw [integral_complex_ofReal, integral_complex_ofReal] at he
  exact Complex.ofReal_injective he

end PathUAM.GridMeasure
#print axioms PathUAM.GridMeasure.integral_eq_of_characters
#print axioms PathUAM.GridMeasure.measure_eq_of_characters
