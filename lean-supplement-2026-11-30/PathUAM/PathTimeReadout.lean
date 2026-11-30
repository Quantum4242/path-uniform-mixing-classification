import PathUAM.PathFiniteReadout
import PathUAM.PathPhaseHaar
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

noncomputable section
open MeasureTheory Set
open scoped BigOperators NNReal ENNReal

namespace PathUAM.Phase

def flow (a : Fin m → ℝ) (t : ℝ) : group a :=
  ⟨_, (orbit a).le_topologicalClosure
    (show (fun i => Circle.exp (t * a i)) ∈ orbit a from ⟨t, rfl⟩)⟩

theorem dense_flow (a : Fin m → ℝ) : DenseRange (flow a) := by
  let g := fun t : ℝ => fun i => Circle.exp (t * a i)
  exact ((denseRange_inclusion_iff (subset_closure : range g ⊆ closure (range g))).2
    Subset.rfl).comp rangeFactorization_surjective.denseRange
      (continuous_inclusion subset_closure)

/-- One finite atomic time law realizes a vector of continuous phase moments. -/
theorem finite_time_law {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (a : Fin m → ℝ)
    (μ : Measure (group a)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (f : group a → E) (hf : Continuous f) :
    ∃ (k : ℕ) (t : Fin k → ℝ) (w : Fin k → ℝ≥0) (ν : Measure ℝ),
      ν = Measure.sum (fun i => (w i : ℝ≥0∞) • Measure.dirac (t i)) ∧
      IsProbabilityMeasure ν ∧
      (∫ s, f (flow a s) ∂ν) = ∫ z, f z ∂μ := by
  obtain ⟨k,t,p,hp,hm,he⟩ := FiniteReadout.finite_quadrature μ (flow a) (dense_flow a) f hf
  let w (i : Fin k) : ℝ≥0 := ⟨p i,hp i⟩
  have mass : ∑ i, w i = 1 := by exact_mod_cast (show ∑ i, (w i : ℝ) = 1 from hm)
  refine ⟨k,t,w,_,rfl,⟨?_⟩,?_⟩
  · simp [← ENNReal.ofNNReal_finsetSum, mass]
  · rw [integral_sum_dirac (fun i => (ENNReal.coe_ne_top : (w i : ℝ≥0∞) ≠ ∞)), tsum_fintype]
    exact he

end PathUAM.Phase
#print axioms PathUAM.Phase.dense_flow
#print axioms PathUAM.Phase.finite_time_law

