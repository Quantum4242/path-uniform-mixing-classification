import PathUAM.PathGridOddTransport

/-! The density may vanish on a closed set with empty interior.
This is sufficient for the same exact Carathéodory bound. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
namespace PathUAM.GridWeighted
variable {m : ℕ} (a : Fin m → ℝ)

theorem weighted_probability_nonneg (ρ : C(Phase.group a, ℝ))
    (hp : ∀ z, 0 ≤ ρ z) (hm : (∫ z, ρ z ∂Phase.law a) = 1) :
    IsProbabilityMeasure (weightedLaw a ρ) := by
  constructor
  have hi := ρ.continuous.integrable_of_hasCompactSupport
    (μ := Phase.law a) (HasCompactSupport.of_compactSpace _)
  rw [weightedLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun z => hp z), hm] <;> norm_num


theorem weighted_open_pos_dense (ρ : C(Phase.group a, ℝ))
    (hp : Dense {z | 0 < ρ z}) : (weightedLaw a ρ).IsOpenPosMeasure := by
  haveI : (Phase.law a).IsOpenPosMeasure := by unfold Phase.law; infer_instance
  constructor
  intro U ho hne hz
  have hmeas : Measurable (fun z : Phase.group a => ENNReal.ofReal (ρ z)) :=
    (ENNReal.continuous_ofReal.comp ρ.continuous).measurable
  have hzero := (withDensity_apply_eq_zero hmeas).mp
    (show (Phase.law a).withDensity (fun z => ENNReal.ofReal (ρ z)) U = 0 from hz)
  obtain ⟨z,hzpos,hzU⟩ := hp.exists_mem_open ho hne
  have hopen : IsOpen ({z : Phase.group a | 0 < ρ z} ∩ U) :=
    (isOpen_lt continuous_const ρ.continuous).inter ho
  have hsubset : ({z : Phase.group a | 0 < ρ z} ∩ U) ⊆
      {z | ENNReal.ofReal (ρ z) ≠ 0} ∩ U := by
    intro x hx
    exact ⟨ne_of_gt (ENNReal.ofReal_pos.mpr hx.1),hx.2⟩
  exact (hopen.measure_ne_zero (Phase.law a) ⟨z,hzpos,hzU⟩)
    (le_antisymm ((measure_mono hsubset).trans_eq hzero) bot_le)

theorem weighted_integral_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : C(Phase.group a, ℝ)) (hp : ∀ z, 0 ≤ ρ z) (f : Phase.group a → E) :
    (∫ z, f z ∂weightedLaw a ρ) = ∫ z, ρ z • f z ∂Phase.law a := by
  unfold weightedLaw
  have hmeas : Measurable (fun z : Phase.group a => ENNReal.ofReal (ρ z)) :=
    (ENNReal.continuous_ofReal.comp ρ.continuous).measurable
  have htop : ∀ᵐ z ∂Phase.law a, ENNReal.ofReal (ρ z) < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul (μ := Phase.law a) hmeas htop f]
  have hr (z : Phase.group a) : (ENNReal.ofReal (ρ z)).toReal = ρ z :=
    ENNReal.toReal_ofReal hp z
  simp_rw [hr]


theorem weighted_grid_full_support {ι : Type*} [Fintype ι]
    (ha : ∀ i, IsAlgebraic ℤ (a i)) (δ t0 : ℝ)
    (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0)
    (ρ : C(Phase.group a, ℝ)) (hp : ∀ z, 0 ≤ ρ z) (hpos : Dense {z | 0 < ρ z})
    (hm : (∫ z, ρ z ∂Phase.law a) = 1)
    (f : Phase.group a → (ι → ℝ)) (hf : Continuous f) :
    ∃ (k : ℕ) (j : Fin k → ℕ) (w : Fin k → ℝ),
      k ≤ Fintype.card ι+1 ∧ (∀ i, 0<w i) ∧ ∑ i,w i=1 ∧
      ∑ i,w i • f (Phase.flow a (t0+δ*(j i:ℝ))) =
        ∫ z, ρ z • f z ∂Phase.law a := by
  letI := weighted_probability_nonneg a ρ hp hm
  letI := weighted_open_pos_dense a ρ hpos
  obtain ⟨k,j,w,hk,hw,hs,he⟩ :=
    GridDensity.algebraic_grid_moments a δ ha hδ hd t0 (weightedLaw a ρ) f hf
  exact ⟨k,j,w,hk,hw,hs,he.trans (weighted_integral_nonneg a ρ hp f)⟩


end PathUAM.GridWeighted

namespace PathUAM.GridPathReadout
theorem cosine_grid_full_support {m : ℕ} {ι : Type*} [Fintype ι]
    (a : Fin m → ℝ) (ha : ∀ i, IsAlgebraic ℤ (a i))
    (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0)
    (c : ι → Fin m → ℤ) (y : ι → ℝ) (ρ : C(Phase.group a, ℝ))
    (hp : ∀ z, 0≤ρ z) (hpos : Dense {z | 0<ρ z}) (hm : (∫ z,ρ z ∂Phase.law a)=1)
    (hy : ∀ x, (∫ z,ρ z*Phase.cosine a (c x) z ∂Phase.law a)=y x) :
    ∃ (k : ℕ) (j : Fin k → ℕ) (w : Fin k → ℝ≥0),
      k≤Fintype.card ι+1 ∧ (∑ i,w i)=1 ∧
      ∀ x, ∑ i,(w i:ℝ)*Real.cos ((t0+δ*(j i:ℝ))*Phase.freq a (c x))=y x := by
  classical
  let f (z : Phase.group a) (x : ι) := Phase.cosine a (c x) z
  have hf : Continuous f := continuous_pi fun x => by
    change Continuous (fun z : Phase.group a => ((Phase.char (c x) z.val):ℂ).re)
    exact Complex.continuous_re.comp (GridCharacters.monomial a (c x)).continuous
  obtain ⟨k,j,p,hk,hwpos,hs,he⟩ :=
    GridWeighted.weighted_grid_full_support a ha δ t0 hδ hd ρ hp hpos hm f hf
  have hi : Integrable (fun z => ρ z • f z) (Phase.law a) :=
    (ρ.continuous.smul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let w (i : Fin k) : ℝ≥0 := ⟨p i,(hwpos i).le⟩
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


theorem continuous_flow {m : ℕ} (a : Fin m → ℝ) : Continuous (Phase.flow a) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i => Circle.continuous_exp.comp (continuous_id.mul continuous_const)

theorem dense_cosine_lt_one {m : ℕ} (a : Fin m → ℝ) (v : Fin m → ℤ)
    (hn : Phase.freq a v ≠ 0) :
    Dense {z | Phase.cosine a v z < 1} := by
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨z,⟨t,rfl⟩,ht⟩ := (Phase.dense_flow a).exists_mem_open hU hne
  have hpre : IsOpen ((Phase.flow a) ⁻¹' U) := hU.preimage (continuous_flow a)
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hpre t ht
  let c := Phase.freq a v
  by_cases h : Real.cos (t*c) < 1
  · exact ⟨Phase.flow a t,ht,by simpa [cosine_on_flow,c] using h⟩
  have htcos : Real.cos (t*c)=1 := le_antisymm (Real.cos_le_one _) (le_of_not_gt h)
  have htsin : Real.sin (t*c)=0 := Real.sin_eq_zero_iff_cos_eq.mpr (Or.inl htcos)
  let s : ℝ := min (ε/2) (Real.pi/(|c|+1))
  have hs : 0<s := lt_min (by positivity) (by positivity)
  have hsε : s<ε := (min_le_left _ _).trans_lt (by linarith)
  have hab : |s*c|<2*Real.pi := by
    rw [abs_mul,abs_of_pos hs]
    have hsle : s≤Real.pi/(|c|+1) := min_le_right _ _
    have hden : 0<|c|+1 := by positivity
    have hb := (le_div_iff₀ hden).mp hsle
    nlinarith [Real.pi_pos]
  have hcne : s*c≠0 := mul_ne_zero hs.ne' hn
  have hc : Real.cos (s*c)<1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) ?_
    exact fun he => hcne ((Real.cos_eq_one_iff_of_lt_of_lt (abs_lt.mp hab).1
      (abs_lt.mp hab).2).mp he)
  have hnew : Phase.flow a (t+s) ∈ U := by
    apply hball
    rw [Metric.mem_ball,Real.dist_eq]
    rw [show t+s-t=s by ring,abs_of_pos hs]
    exact hsε
  refine ⟨Phase.flow a (t+s),hnew,?_⟩
  rw [Set.mem_setOf_eq,cosine_on_flow,add_mul,Real.cos_add]
  change Real.cos (t*c)*Real.cos (s*c)-Real.sin (t*c)*Real.sin (s*c)<1
  rw [htcos,htsin,one_mul,zero_mul,sub_zero]
  exact hc

end PathUAM.GridPathReadout
#print axioms PathUAM.GridWeighted.weighted_probability_nonneg
#print axioms PathUAM.GridWeighted.weighted_open_pos_dense
#print axioms PathUAM.GridWeighted.weighted_integral_nonneg
#print axioms PathUAM.GridWeighted.weighted_grid_full_support
#print axioms PathUAM.GridPathReadout.cosine_grid_full_support
#print axioms PathUAM.GridPathReadout.continuous_flow
#print axioms PathUAM.GridPathReadout.dense_cosine_lt_one
