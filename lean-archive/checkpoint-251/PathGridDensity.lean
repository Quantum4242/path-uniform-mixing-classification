import PathUAM.PathGridMeasure
import PathUAM.PathGridOrbit
import PathUAM.PathReadoutBounds
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Density of an algebraic time grid in its actual continuous phase group.
Use the normalized Haar law on the closed cyclic subgroup and uniqueness
of measures from the integer characters. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace PathUAM.GridDensity
variable {m : ℕ} (a : Fin m → ℝ) (δ : ℝ)

def cyclic : ClosedSubgroup (Phase.group a) :=
  ⟨(Subgroup.zpowers (Phase.flow a δ)).topologicalClosure,
    (Subgroup.zpowers (Phase.flow a δ)).isClosed_topologicalClosure⟩

local instance : IsTopologicalGroup (cyclic a δ) :=
  inferInstanceAs (IsTopologicalGroup (cyclic a δ).toSubgroup)
local instance : MeasurableSpace (cyclic a δ) := borel _
local instance : BorelSpace (cyclic a δ) := ⟨rfl⟩

def cyclicLaw : Measure (cyclic a δ) := Measure.haarMeasure ⊤
local instance : IsProbabilityMeasure (cyclicLaw a δ) where
  measure_univ := by
    change Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (cyclic a δ)) Set.univ = 1
    simpa using (Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (cyclic a δ))))
local instance : (cyclicLaw a δ).IsMulLeftInvariant := by unfold cyclicLaw; infer_instance

def inclusion : cyclic a δ → Phase.group a := Subtype.val

theorem inclusion_continuous : Continuous (inclusion a δ) := continuous_subtype_val

def pushedLaw : Measure (Phase.group a) :=
  (cyclicLaw a δ).map (inclusion a δ)

local instance : IsProbabilityMeasure (pushedLaw a δ) := by
  unfold pushedLaw
  exact (Measure.isProbabilityMeasure_map_iff
    (inclusion_continuous a δ).measurable.aemeasurable).2 inferInstance

theorem cyclic_character (ha : ∀ i, IsAlgebraic ℤ (a i))
    (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0) (v : Fin m → ℤ) :
    (∫ x, GridCharacters.monomial a v x ∂pushedLaw a δ) =
      if Phase.freq a v = 0 then 1 else 0 := by
  rw [pushedLaw, integral_map (inclusion_continuous a δ).measurable.aemeasurable
    (GridCharacters.monomial a v).continuous.aestronglyMeasurable]
  split_ifs with h
  · have hall := (Phase.annihilator a v).mpr h
    have he (z : cyclic a δ) : GridCharacters.monomial a v (inclusion a δ z) = 1 := by
      change (Phase.char v z.val.val : ℂ) = 1
      rw [hall z.val]
      rfl
    simp [he]
  · let y : cyclic a δ :=
      ⟨Phase.flow a δ, (Subgroup.zpowers (Phase.flow a δ)).le_topologicalClosure
        (Subgroup.mem_zpowers _)⟩
    let F := fun z : cyclic a δ => GridCharacters.monomial a v (inclusion a δ z)
    have hm (z : cyclic a δ) : F (y*z) = F y * F z := by
      simp [F, GridCharacters.monomial, inclusion, Phase.char, mul_zpow,
        Finset.prod_mul_distrib]
    have hne : F y ≠ 1 := by
      intro he
      have hc : Phase.char v (fun i => Circle.exp (δ * a i)) = 1 := by
        apply Subtype.ext
        exact he
      exact h ((GridArithmetic.step_character_iff a ha v δ hδ hd).mp hc)
    have he := integral_mul_left_eq_self (μ := cyclicLaw a δ) F y
    simp_rw [hm] at he
    rw [integral_const_mul] at he
    change (∫ z, F z ∂cyclicLaw a δ) = 0
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hne)
    rw [sub_mul,he,one_mul,sub_self]

theorem pushed_eq_haar (ha : ∀ i, IsAlgebraic ℤ (a i))
    (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0) :
    pushedLaw a δ = Phase.law a := by
  apply GridMeasure.measure_eq_of_characters a
  intro v
  rw [cyclic_character a δ ha hδ hd v]
  exact (Phase.haar_character a v).symm

theorem dense_zpow (ha : ∀ i, IsAlgebraic ℤ (a i))
    (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0) :
    DenseRange (fun j : ℤ => Phase.flow a δ ^ j) := by
  have hclosed : IsClosed (cyclic a δ : Set (Phase.group a)) := (cyclic a δ).isClosed'
  have hzero : pushedLaw a δ (cyclic a δ : Set (Phase.group a))ᶜ = 0 := by
    rw [pushedLaw, Measure.map_apply (inclusion_continuous a δ).measurable
      hclosed.isOpen_compl.measurableSet]
    have he : inclusion a δ ⁻¹' (cyclic a δ : Set (Phase.group a))ᶜ = ∅ := by
      ext z
      simp [inclusion,z.property]
    rw [he,measure_empty]
  rw [pushed_eq_haar a δ ha hδ hd] at hzero
  haveI : (Phase.law a).IsOpenPosMeasure := by unfold Phase.law; infer_instance
  have hall : ∀ z : Phase.group a, z ∈ cyclic a δ := by
    intro z
    by_contra hn
    exact (ne_of_gt (hclosed.isOpen_compl.measure_pos (Phase.law a) ⟨z,hn⟩)) hzero
  intro z
  change z ∈ closure (range (fun j : ℤ => Phase.flow a δ ^ j))
  rw [← Subgroup.coe_zpowers, ← Subgroup.topologicalClosure_coe]
  exact hall z

theorem dense_grid (ha : ∀ i, IsAlgebraic ℤ (a i))
    (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0) (t0 : ℝ) :
    DenseRange (fun j : ℕ => Phase.flow a (t0+δ*j)) :=
  GridOrbit.dense_grid_of_dense_zpow a t0 δ (dense_zpow a δ ha hδ hd)

theorem algebraic_grid_moments {ι : Type*} [Fintype ι]
    (ha : ∀ i, IsAlgebraic ℤ (a i)) (hδ : IsAlgebraic ℤ δ)
    (hd : δ ≠ 0) (t0 : ℝ)
    (μ : Measure (Phase.group a)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (f : Phase.group a → (ι → ℝ)) (hf : Continuous f) :
    ∃ (k : ℕ) (j : Fin k → ℕ) (w : Fin k → ℝ),
      k≤Fintype.card ι+1 ∧ (∀ i,0<w i) ∧
      ∑ i,w i=1 ∧
      ∑ i,w i • f (Phase.flow a (t0+δ*(j i:ℝ)))=∫ x,f x ∂μ :=
  ReadoutBounds.grid_moments a t0 δ (dense_grid a δ ha hδ hd t0) μ f hf

end PathUAM.GridDensity
#print axioms PathUAM.GridDensity.inclusion_continuous
#print axioms PathUAM.GridDensity.cyclic_character
#print axioms PathUAM.GridDensity.pushed_eq_haar
#print axioms PathUAM.GridDensity.dense_zpow
#print axioms PathUAM.GridDensity.dense_grid
#print axioms PathUAM.GridDensity.algebraic_grid_moments
