import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.OpenPos

open Set MeasureTheory
open scoped BigOperators
noncomputable section
namespace PathUAM.FiniteReadout

variable {X T E : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
  (d : T → X) (hd : DenseRange d) (f : X → E) (hf : Continuous f)

include hd hf in
private theorem full_span_mean (span : affineSpan ℝ (range (f ∘ d)) = ⊤) :
    (∫ x, f x ∂μ) ∈ convexHull ℝ (range (f ∘ d)) := by
  let C := convexHull ℝ (range (f ∘ d))
  let z := ∫ x, f x ∂μ
  have hc : Convex ℝ C := convex_convexHull ..
  have hi : (interior C).Nonempty := hc.interior_nonempty_iff_affineSpan_eq_top.mpr (by
    simpa [C,affineSpan_convexHull] using span)
  suffices z ∈ interior C from interior_subset this
  by_contra hn
  obtain ⟨l,sep⟩ := geometric_hahn_banach_open_point hc.interior isOpen_interior hn
  have leC {a : E} (ha : a ∈ C) : l a ≤ l z := by
    have hs : closure (interior C) ⊆ {y | l y ≤ l z} := closure_minimal
      (fun y hy => (sep y hy).le) (isClosed_le l.continuous continuous_const)
    rw [hc.closure_interior_eq_closure_of_nonempty_interior hi] at hs
    exact hs (subset_closure ha)
  have leX (x) : l (f x) ≤ l z := hd.induction_on x
    (isClosed_le (l.continuous.comp hf) continuous_const)
    (fun t => leC (subset_convexHull ℝ _ (mem_range_self t)))
  have fi := hf.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have li := (l.continuous.comp hf).integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have ae : (fun x => l (f x)) =ᵐ[μ] (fun _ => l z) := by
    apply (integral_eq_iff_of_ae_le li (integrable_const _) (Filter.Eventually.of_forall leX)).mp
    change (∫ x, l (f x) ∂μ) = _
    rw [l.integral_comp_comm fi, integral_const]; simp [z]
  have eqall := Measure.eq_of_ae_eq ae (l.continuous.comp hf) continuous_const
  have eqC : C ⊆ {y | l y = l z} := convexHull_min
    (by rintro _ ⟨t,rfl⟩; exact congrFun eqall (d t))
    (by intro a ha b hb s t hs ht hst; change l a = l z at ha; change l b = l z at hb
        change l (s • a + t • b) = l z
        simp only [map_add,map_smul,smul_eq_mul,ha,hb,← add_mul,hst,one_mul])
  obtain ⟨a,ha⟩ := hi
  exact (sep a ha).ne (eqC (interior_subset ha))

include hd hf in
/-- Exact finite quadrature on any dense parameter set for finitely many
continuous real moments and a full-support probability measure. The
ambient moments can satisfy arbitrary affine dependencies. -/
theorem finite_quadrature [Nonempty T] :
    ∃ (k : ℕ) (t : Fin k → T) (w : Fin k → ℝ), (∀ i, 0 ≤ w i) ∧
      ∑ i, w i = 1 ∧ ∑ i, w i • f (d (t i)) = ∫ x, f x ∂μ := by
  classical
  let t₀ : T := Classical.choice inferInstance
  let b := f (d t₀)
  let S := range (fun t => f (d t) - b)
  let W := Submodule.span ℝ S
  have inside (x : X) : f x-b ∈ W := hd.induction_on x
    (W.isClosed_of_finiteDimensional.preimage (hf.sub continuous_const))
    (fun t => Submodule.subset_span (mem_range_self t))
  let g (x : X) : W := ⟨f x-b, inside x⟩
  have hg : Continuous g := (hf.sub continuous_const).subtype_mk _
  have hR : range (g ∘ d) = (Subtype.val : W → E) ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨t,rfl⟩; exact mem_range_self t
    · rintro ⟨t,ht⟩; exact ⟨t,Subtype.ext ht⟩
  have h0 : (0 : W) ∈ range (g ∘ d) := ⟨t₀,Subtype.ext (sub_self _)⟩
  have span : affineSpan ℝ (range (g ∘ d)) = ⊤ := by
    rw [affineSpan_eq_span_of_zero_mem (subset_affineSpan ℝ _ h0), hR, Submodule.span_span_coe_preimage]
    rfl
  obtain ⟨ι,inst,w,z,hw,hm,hz,hs⟩ := mem_convexHull_iff_exists_fintype.mp (full_span_mean μ d hd g hg span)
  choose t ht using hz
  let e := (Fintype.equivFin ι).symm
  refine ⟨_,t ∘ e,w ∘ e,fun i => hw _,e.sum_comp w |>.trans hm,?_⟩
  change (∑ i, (fun j => w j • f (d (t j))) (e i)) = _
  rw [e.sum_comp (fun j => w j • f (d (t j)))]
  have hi := hg.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have he := congrArg (fun x : W => (x : E)) hs
  have hshift : ∀ i, f (d (t i)) = (z i : E)+b := by
    intro i
    have h := congrArg (fun x : W => (x : E)) (ht i)
    change f (d (t i))-b = (z i : E) at h
    exact sub_eq_iff_eq_add.mp h
  simp_rw [hshift,smul_add]
  rw [Finset.sum_add_distrib,← Finset.sum_smul,hm,one_smul]
  have he' : ∑ i, w i • (z i : E) = W.subtypeL (∫ x, g x ∂μ) := by simpa using he
  rw [he',← W.subtypeL.integral_comp_comm hi]
  change (∫ x, f x-b ∂μ) + b = _
  rw [integral_sub (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (integrable_const _)]
  simp

end PathUAM.FiniteReadout
#print axioms PathUAM.FiniteReadout.finite_quadrature


