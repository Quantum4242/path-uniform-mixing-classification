import Mathlib.Analysis.Complex.Circle
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace PathUAM.Phase

variable {m : ℕ}
def orbit (a : Fin m → ℝ) : Subgroup (Fin m → Circle) where
  carrier := Set.range (fun t : ℝ => fun i => Circle.exp (t*a i))
  one_mem' := ⟨0, by ext i; simp⟩
  mul_mem' := by
    rintro _ _ ⟨t,rfl⟩ ⟨s,rfl⟩
    exact ⟨t+s, funext (fun i => by simp [add_mul, Circle.exp_add])⟩
  inv_mem' := by
    rintro _ ⟨t,rfl⟩
    exact ⟨-t, funext (fun i => by simp)⟩

def group (a : Fin m → ℝ) : ClosedSubgroup (Fin m → Circle) :=
  ⟨(orbit a).topologicalClosure, (orbit a).isClosed_topologicalClosure⟩

instance (a : Fin m → ℝ) : IsTopologicalGroup (group a) :=
  inferInstanceAs (IsTopologicalGroup (group a).toSubgroup)

instance (a : Fin m → ℝ) : MeasurableSpace (group a) := borel _
instance (a : Fin m → ℝ) : BorelSpace (group a) := ⟨rfl⟩

def law (a : Fin m → ℝ) : Measure (group a) := Measure.haarMeasure ⊤

instance (a : Fin m → ℝ) : IsProbabilityMeasure (law a) where
  measure_univ := by
    change Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (group a)) Set.univ = 1
    simpa using (Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (group a))))

instance (a : Fin m → ℝ) : (law a).IsMulLeftInvariant := by unfold law; infer_instance

def freq (a : Fin m → ℝ) (v : Fin m → ℤ) := ∑ i, (v i : ℝ)*a i

def char (v : Fin m → ℤ) (z : Fin m → Circle) : Circle := ∏ i, z i ^ v i

theorem on_flow (a : Fin m → ℝ) (v : Fin m → ℤ) (t : ℝ) :
    char v (fun i => Circle.exp (t*a i)) = Circle.exp (t*freq a v) := by
  unfold char freq
  rw [Finset.mul_sum]
  have expSum (s : Finset (Fin m)) (g : Fin m → ℝ) : Circle.exp (∑ i ∈ s, g i) = ∏ i ∈ s, Circle.exp (g i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [hi, Circle.exp_add, ih]
  rw [expSum]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Circle.exp_intCast_mul]
  ring_nf

/-- Exact annihilator criterion for the closure of the actual time orbit. -/
theorem annihilator (a : Fin m → ℝ) (v : Fin m → ℤ) :
    (∀ z : group a, char v z.val = 1) ↔ freq a v = 0 := by
  constructor
  · intro hall
    by_contra h
    let t := Real.pi / freq a v
    let z : group a := ⟨_,(orbit a).le_topologicalClosure (show
      (fun i => Circle.exp (t*a i)) ∈ orbit a from ⟨t,rfl⟩)⟩
    have hh := hall z
    change char v (fun i => Circle.exp (t*a i)) = 1 at hh
    rw [on_flow, show t*freq a v = Real.pi by exact div_mul_cancel₀ _ h] at hh
    exact Circle.exp_pi_ne_one hh
  · intro h z
    have cont : Continuous (char v) := by unfold char; fun_prop
    have incl : (orbit a : Set (Fin m → Circle)) ⊆ {x | char v x = 1} := by
      rintro _ ⟨t,rfl⟩
      simp [on_flow,h]
    exact closure_minimal incl (isClosed_eq cont continuous_const) z.property

/-- Character integral against the normalized Haar law of the phase closure. -/
theorem haar_character (a : Fin m → ℝ) (v : Fin m → ℤ) :
    (∫ z : group a, (char v z.val : ℂ) ∂law a) = if freq a v = 0 then 1 else 0 := by
  split_ifs with h
  · simp [(annihilator a v).mpr h]
  · have hn := mt (annihilator a v).mp h
    push Not at hn
    obtain ⟨y,hy⟩ := hn
    let F := fun z : group a => (char v z.val : ℂ)
    have mulF (z : group a) : F (y*z) = F y * F z := by
      simp [F,char,mul_zpow,Finset.prod_mul_distrib]
    have he := integral_mul_left_eq_self (μ := law a) F y
    simp_rw [mulF] at he
    rw [integral_const_mul] at he
    have hn' : F y ≠ 1 := fun eq => hy (Subtype.ext eq)
    change (∫ z, F z ∂law a) = 0
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hn')
    rw [sub_mul,he,one_mul,sub_self]

def cosine (a : Fin m → ℝ) (v : Fin m → ℤ) (z : group a) := (char v z.val : ℂ).re

private theorem continuous_character (a : Fin m → ℝ) (v : Fin m → ℤ) :
    Continuous (fun z : group a => (char v z.val : ℂ)) := by
  have hc : Continuous (char v) := by unfold char; fun_prop
  exact continuous_subtype_val.comp (hc.comp continuous_subtype_val)

theorem haar_cosine (a : Fin m → ℝ) (v : Fin m → ℤ) :
    (∫ z, cosine a v z ∂law a) = if freq a v = 0 then 1 else 0 := by
  have hint := (continuous_character a v).integrable_of_hasCompactSupport
    (μ := law a) (HasCompactSupport.of_compactSpace _)
  change (∫ z : group a, RCLike.re (char v z.val : ℂ) ∂law a) = _
  rw [integral_re hint, haar_character]
  split_ifs <;> simp

/-- The cosine Gram matrix on the time-orbit closure, including all
frequency collisions and zero modes. -/
theorem haar_gram (a : Fin m → ℝ) (v w : Fin m → ℤ) :
    (∫ z, cosine a v z * cosine a w z ∂law a) =
      ((if freq a (v+w) = 0 then 1 else 0) + (if freq a (v-w) = 0 then 1 else 0)) / 2 := by
  have ident (z : group a) :
      cosine a v z * cosine a w z = (cosine a (v+w) z + cosine a (v-w) z)/2 := by
    have plus : char (v+w) z.val = char v z.val * char w z.val := by
      simp [char,zpow_add,Finset.prod_mul_distrib]
    have minus : char (v-w) z.val = char v z.val * (char w z.val)⁻¹ := by
      simp [char,sub_eq_add_neg,zpow_add,Finset.prod_mul_distrib,Finset.prod_inv_distrib]
    simp only [cosine,plus,minus,Circle.coe_mul,Circle.coe_inv_eq_conj,Complex.mul_re,
      Complex.conj_re,Complex.conj_im]
    ring
  have hint (u : Fin m → ℤ) : Integrable (cosine a u) (law a) :=
    (Complex.continuous_re.comp (continuous_character a u)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [ident, div_eq_mul_inv]
  rw [integral_mul_const, integral_add (hint _) (hint _), haar_cosine, haar_cosine]

#print axioms haar_cosine
#print axioms haar_gram
end PathUAM.Phase
#print axioms PathUAM.Phase.on_flow
#print axioms PathUAM.Phase.annihilator
#print axioms PathUAM.Phase.haar_character



