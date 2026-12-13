import PathUAM.PathNecessityCollision
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! Necessary linear equations for the actual probability law.
This is the measure-theoretic half of the forced-coherence argument.
The separate discrete-cosine coefficient recovery is not assumed here. -/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace PathUAM.Necessity
open Spectrum

theorem integrable_coherence {N : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (r s : Fin N) : Integrable (fun t : ℝ => Real.cos (t*(value r-value s))) μ := by
  apply Integrable.of_bound (by fun_prop) 1
  exact Filter.Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩

theorem coherence_symm {N : ℕ} (μ : Measure ℝ) (r s : Fin N) :
    coherence μ r s=coherence μ s r := by
  unfold coherence
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by
    rw [show t*(value r-value s)= -(t*(value s-value r)) by ring,Real.cos_neg]

theorem coherence_diag {N : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (r : Fin N) : coherence μ r r=1 := by
  simp [coherence]

theorem coherence_reflected {N : ℕ} (μ : Measure ℝ) (r s : Fin N) :
    coherence μ r.rev s.rev=coherence μ r s := by
  have hv (j : Fin N) : value j.rev= -value j := by
    simp [value,angle_rev,Real.cos_pi_sub]
  unfold coherence
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by
    rw [hv,hv,show t*(-value r-(-value s))= -(t*(value r-value s)) by ring,
      Real.cos_neg]

theorem integrated_expansion {N : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (i j : Fin N) :
    (∫ t, Walk.mixing N t i j ∂μ) =
      ∑ r : Fin N, ∑ s : Fin N, projector r i j*projector s i j*coherence μ r s := by
  simp_rw [mixing_expansion]
  rw [integral_finsetSum Finset.univ]
  · apply Finset.sum_congr rfl
    intro r _
    rw [integral_finsetSum Finset.univ]
    · simp only [coherence,integral_const_mul]
    · intro s _
      exact (integrable_coherence μ r s).const_mul _
  · intro r _
    apply integrable_finsetSum
    intro s _
    exact (integrable_coherence μ r s).const_mul _

theorem uniform_linear_constraints {N : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hu : ∀ i j : Fin N, (∫ t, Walk.mixing N t i j ∂μ)=1/(N:ℝ))
    (i j : Fin N) :
    ∑ r : Fin N, ∑ s : Fin N,
      projector r i j*projector s i j*(coherence μ r s-targetGram r s)=0 := by
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  rw [← integrated_expansion,hu,target_uniform,sub_self]

end PathUAM.Necessity
#print axioms PathUAM.Necessity.integrable_coherence
#print axioms PathUAM.Necessity.coherence_symm
#print axioms PathUAM.Necessity.coherence_diag
#print axioms PathUAM.Necessity.coherence_reflected
#print axioms PathUAM.Necessity.integrated_expansion
#print axioms PathUAM.Necessity.uniform_linear_constraints
