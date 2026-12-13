import PathUAM.PathTimeReadout
import PathUAM.PathEvenMarks
import PathUAM.PathZZZOddMoments
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! DP common readout: retain the actual dense parameter set while
compressing the finite quadrature to the Carathéodory bound.
Grid density is a separate hypothesis, not a theorem of this module.
The original quadrature theorem supplies membership in the convex
hull, and the pinned Mathlib affine-independence theorem compresses it. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace PathUAM.FiniteReadout

variable {X T E : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem bounded_quadrature [Nonempty T]
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (d : T → X) (hd : DenseRange d) (f : X → E) (hf : Continuous f) :
    ∃ (k : ℕ) (t : Fin k → T) (w : Fin k → ℝ),
      k≤Module.finrank ℝ E+1 ∧ (∀ i,0<w i) ∧
      ∑ i,w i=1 ∧ ∑ i,w i • f (d (t i))=∫ x,f x ∂μ := by
  classical
  obtain ⟨k,t,w,hw,hm,he⟩ := finite_quadrature μ d hd f hf
  have hmem : (∫ x,f x ∂μ) ∈ convexHull ℝ (range (f ∘ d)) :=
    mem_convexHull_of_exists_fintype w (fun i => f (d (t i)))
      hw hm (fun i => ⟨t i,rfl⟩) he
  obtain ⟨ι,inst,z,p,hz,hi,hp,hpm,hpe⟩ :=
    eq_pos_convex_span_of_mem_convexHull hmem
  letI : Fintype ι := inst
  have hcard : Fintype.card ι≤Module.finrank ℝ E+1 :=
    hi.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  have ht : ∀ i,∃ t : T,f (d t)=z i := fun i => hz (mem_range_self i)
  choose ts hts using ht
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι,ts ∘ e,p ∘ e,hcard,fun i => hp (e i),?_,?_⟩
  · exact (e.sum_comp p).trans hpm
  · change (∑ i,(fun j => p j • f (d (ts j))) (e i))=_
    rw [e.sum_comp (fun j => p j • f (d (ts j)))]
    simp_rw [hts]
    exact hpe

/-- For a finite vector of real moments the bound is the number of
coordinates plus one. The parameter space need not be the real line. -/
theorem bounded_moment_quadrature {ι : Type*} [Fintype ι] [Nonempty T]
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (d : T → X) (hd : DenseRange d)
    (f : X → (ι → ℝ)) (hf : Continuous f) :
    ∃ (k : ℕ) (t : Fin k → T) (w : Fin k → ℝ),
      k≤Fintype.card ι+1 ∧ (∀ i,0<w i) ∧
      ∑ i,w i=1 ∧ ∑ i,w i • f (d (t i))=∫ x,f x ∂μ := by
  simpa only [Module.finrank_pi] using bounded_quadrature μ d hd f hf

end PathUAM.FiniteReadout

namespace PathUAM.ReadoutBounds

/-- One strict-triangle target and one closed-triangle target are
exactly a square of ordered pairs. -/
def oddEquiv (m : ℕ) : OddMoments.Target m ≃ Fin m × Fin m where
  toFun
    | .inl p => (p.val.2,p.val.1)
    | .inr p => p.val
  invFun p :=
    if h : p.2<p.1 then .inl ⟨(p.2,p.1),h⟩
    else .inr ⟨p,le_of_not_gt h⟩
  left_inv := by
    rintro (⟨⟨i,j⟩,h⟩|⟨⟨i,j⟩,h⟩)
    · simp [h]
    · simp [not_lt_of_ge h]
  right_inv := by
    rintro ⟨i,j⟩
    by_cases h : j<i <;> simp [h]

theorem odd_mark_card (m : ℕ) : Fintype.card (OddMoments.Target m)=m^2 := by
  rw [Fintype.card_congr (oddEquiv m)]
  simp [pow_two]

/-- The even-path marks consist of an ordered square, plus one
additional singleton coordinate per positive energy. -/
def evenEquiv (m : ℕ) :
    EvenCorrection.Mark m ≃ (Fin m × Fin m) ⊕ Fin m where
  toFun
    | .inl i => .inl (i,i)
    | .inr (.inl i) => .inr i
    | .inr (.inr (p,b)) =>
      if b then .inl (p.val.2,p.val.1) else .inl p.val
  invFun
    | .inr i => .inr (.inl i)
    | .inl (i,j) =>
      if h : i<j then .inr (.inr (⟨(i,j),h⟩,false))
      else if h' : j<i then .inr (.inr (⟨(j,i),h'⟩,true))
      else .inl i
  left_inv := by
    intro x
    rcases x with i|x
    · simp
    · rcases x with i|⟨p,b⟩
      · rfl
      · rcases p with ⟨⟨i,j⟩,h⟩
        cases b <;> simp [h,not_lt_of_ge h.le]
  right_inv := by
    intro x
    rcases x with ⟨i,j⟩|i
    · by_cases h : i<j
      · simp [h]
      · by_cases h' : j<i
        · simp [h,h']
        · have he : i=j := le_antisymm (le_of_not_gt h') (le_of_not_gt h)
          subst j
          simp
    · rfl

theorem even_mark_card (m : ℕ) : Fintype.card (EvenCorrection.Mark m)=m*(m+1) := by
  rw [Fintype.card_congr (evenEquiv m)]
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  rw [Nat.mul_add,Nat.mul_one]

/-- A dense prescribed time grid gives bounded positive quadrature,
with actual nonnegative grid indices, rather than approximations to
the original moment vector. The proof of density is deliberately
separate from this statement. -/
theorem grid_moments {m : ℕ} {ι : Type*} [Fintype ι]
    (a : Fin m → ℝ) (t0 δ : ℝ)
    (hd : DenseRange (fun j : ℕ => Phase.flow a (t0+δ*j)))
    (μ : Measure (Phase.group a)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (f : Phase.group a → (ι → ℝ)) (hf : Continuous f) :
    ∃ (k : ℕ) (j : Fin k → ℕ) (w : Fin k → ℝ),
      k≤Fintype.card ι+1 ∧ (∀ i,0<w i) ∧
      ∑ i,w i=1 ∧
      ∑ i,w i • f (Phase.flow a (t0+δ*(j i:ℝ)))=∫ x,f x ∂μ :=
  FiniteReadout.bounded_moment_quadrature μ
    (fun j : ℕ => Phase.flow a (t0+δ*j)) hd f hf

end PathUAM.ReadoutBounds
#print axioms PathUAM.FiniteReadout.bounded_quadrature
#print axioms PathUAM.FiniteReadout.bounded_moment_quadrature
#print axioms PathUAM.ReadoutBounds.odd_mark_card
#print axioms PathUAM.ReadoutBounds.even_mark_card
#print axioms PathUAM.ReadoutBounds.grid_moments
