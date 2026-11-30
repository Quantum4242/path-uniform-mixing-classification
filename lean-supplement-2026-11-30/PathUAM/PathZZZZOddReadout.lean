import PathUAM.PathZZZOddMoments
import PathUAM.PathTimeReadout
import PathUAM.PathCorrection
import Mathlib.Topology.ContinuousMap.Algebra

noncomputable section
open MeasureTheory
open scoped BigOperators NNReal ENNReal
namespace PathUAM.OddMoments

abbrev H (m : ℕ) := Phase.group (energy m)

def moment (x : Target m) : C(H m, ℝ) where
  toFun := Phase.cosine (energy m) (code x)
  continuous_toFun := by
    have hc : Continuous (Phase.char (code x)) := by unfold Phase.char; fun_prop
    exact Complex.continuous_re.comp (continuous_subtype_val.comp (hc.comp continuous_subtype_val))

def expectation (m : ℕ) : C(H m, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ z, f z ∂Phase.law (energy m)
  map_add' f g := integral_add
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  map_smul' _ _ := integral_const_mul ..

/-- Reweight simultaneous Haar quadrature for the mass and weighted moments.
The density may vanish, including at sampled orbit points. -/
theorem time_moments_of_density (m : ℕ) (ρ : C(H m, ℝ)) (y : Target m → ℝ)
    (hρ : ∀ z, 0 ≤ ρ z) (hm : expectation m ρ = 1)
    (hM : ∀ x, expectation m (ρ * moment x) = y x) :
    ∃ (k : ℕ) (t : Fin k → ℝ) (w : Fin k → ℝ≥0),
      (∑ i, w i) = 1 ∧ ∀ x, ∑ i, (w i : ℝ) *
        Real.cos (t i * Phase.freq (energy m) (code x)) = y x := by
  classical
  let f (z : H m) (x : Option (Target m)) : ℝ :=
    match x with
    | none => ρ z
    | some j => ρ z * moment j z
  have hf : Continuous f := continuous_pi fun x => by
    cases x with
    | none => exact ρ.continuous
    | some j => exact ρ.continuous.mul (moment j).continuous
  let a := energy m
  let : (Phase.law a).IsOpenPosMeasure := by unfold Phase.law; infer_instance
  obtain ⟨k,t,p,hp,_,he⟩ := FiniteReadout.finite_quadrature (Phase.law a) (Phase.flow a)
    (Phase.dense_flow a) f hf
  have hi := hf.integrable_of_hasCompactSupport (μ := Phase.law a) (HasCompactSupport.of_compactSpace _)
  have coord (x : Option (Target m)) :
      ∑ i, p i * f (Phase.flow a (t i)) x = ∫ z, f z x ∂Phase.law a := by
    have eq := congrArg (fun v : Option (Target m) → ℝ => v x) he
    exact (show _ = (∫ z, f z ∂Phase.law a) x by
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using eq).trans
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option (Target m) => ℝ) x).integral_comp_comm hi).symm
  let w (i : Fin k) : ℝ≥0 := ⟨p i * ρ (Phase.flow a (t i)), mul_nonneg (hp i) (hρ _)⟩
  refine ⟨k,t,w,?_ ,?_⟩
  · apply NNReal.eq
    push_cast
    exact (coord none).trans hm
  · intro x
    have hc (s : ℝ) : moment x (Phase.flow a s) = Real.cos (s * Phase.freq a (code x)) := by
      change ((Phase.char (code x) (fun i => Circle.exp (s*a i))) : ℂ).re = _
      rw [Phase.on_flow]
      exact Complex.exp_ofReal_mul_I_re _
    change ∑ i, (p i * ρ (Phase.flow a (t i))) * Real.cos (t i * Phase.freq a (code x)) = y x
    simpa only [f,mul_assoc,← hc] using (coord (some x)).trans (hM x)
/-- Exact real-time realization from an arbitrary nonnegative continuous witness
on the odd phase group satisfying the displayed, unnormalized error budget. -/
theorem corrected_time_moments (m : ℕ) (h3 : ¬ 3 ∣ 2*m+1) (F : C(H m, ℝ))
    (T : ℝ) (y : Target m → ℝ) (hT : 0 < T) (hF : ∀ z, 0 ≤ F z)
    (gap : 2 * ∑ x, |T*y x - expectation m (F * moment x)| < T - expectation m F) :
    ∃ (k : ℕ) (t : Fin k → ℝ) (w : Fin k → ℝ≥0),
      (∑ i, w i) = 1 ∧ ∀ x, ∑ i, (w i : ℝ) *
        Real.cos (t i * Phase.freq (energy m) (code x)) = y x := by
  classical
  let L := expectation m
  let ρ := Correction.density L F moment T y
  obtain ⟨hz,ho⟩ := target_orthogonality m h3
  have h1 : L 1 = 1 := by simp [L,expectation]
  have hm : L ρ = 1 := Correction.density_mass L F moment T y hT h1 hz
  have hM (x) : L (ρ * moment x) = y x :=
    Correction.density_moment L F moment T y hT hz ho x
  have hρ (z) : 0 < ρ z := by
    apply Correction.density_positive L (ContinuousMap.evalCLM ℝ z).toLinearMap F moment T y hT rfl (hF z) _ gap
    intro x
    exact (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _)
  exact time_moments_of_density m ρ y (fun z => (hρ z).le) hm hM
/-- The closed half-unit ℓ¹ ball is realized by finite true-time mixtures. -/
theorem time_moments_of_small_norm (m : ℕ) (h3 : ¬ 3 ∣ 2*m+1) (y : Target m → ℝ)
    (hs : 2 * ∑ x, |y x| ≤ 1) :
    ∃ (k : ℕ) (t : Fin k → ℝ) (w : Fin k → ℝ≥0),
      (∑ i, w i) = 1 ∧ ∀ x, ∑ i, (w i : ℝ) *
        Real.cos (t i * Phase.freq (energy m) (code x)) = y x := by
  classical
  let L := expectation m
  let ρ := Correction.density L 0 moment 1 y
  obtain ⟨hz,ho⟩ := target_orthogonality m h3
  apply time_moments_of_density m ρ y
  · intro z
    have bound (x : Target m) : -(2 * |y x|) ≤ (2*y x) * moment x z := by
      have h : |moment x z| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _)
      have h' : |(2*y x) * moment x z| ≤ 2 * |y x| := by
        rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        exact mul_le_of_le_one_right (by positivity) h
      linarith [neg_abs_le ((2*y x)*moment x z)]
    have hb := Finset.sum_le_sum (s := Finset.univ) (fun x _ => bound x)
    rw [Finset.sum_neg_distrib,← Finset.mul_sum] at hb
    have hr : ρ z = 1 + ∑ x, (2*y x) * moment x z := by
      simp [ρ,Correction.density,Correction.numerator,ContinuousMap.sum_apply]
    rw [hr]
    linarith
  · exact Correction.density_mass L 0 moment 1 y one_pos (by simp [L,expectation]) hz
  · exact Correction.density_moment L 0 moment 1 y one_pos hz ho

def pathTarget (m : ℕ) : Target m → ℝ := Sum.elim (fun _ => -(1/(2*(m:ℝ)))) (fun _ => 0)

/-- Exact complete Part I path moment vectors at q = 5 and q = 7. -/
theorem five_seven_time_moments (m : ℕ) (h : m = 2 ∨ m = 3) :
    ∃ (k : ℕ) (t : Fin k → ℝ) (w : Fin k → ℝ≥0),
      (∑ i, w i) = 1 ∧ ∀ x, ∑ i, (w i : ℝ) *
        Real.cos (t i * Phase.freq (energy m) (code x)) = pathTarget m x := by
  apply time_moments_of_small_norm
  · rcases h with rfl | rfl <;> decide
  · have sum_eq : ∑ x, |pathTarget m x| =
        (Fintype.card {p : Fin m × Fin m // p.1 < p.2} : ℝ) * |-(1/(2*(m:ℝ)))| := by
      rw [Fintype.sum_sum_type]
      simp [pathTarget]
    rw [sum_eq]
    rcases h with rfl | rfl
    · rw [show Fintype.card {p : Fin 2 × Fin 2 // p.1 < p.2} = 1 by decide]
      norm_num
    · rw [show Fintype.card {p : Fin 3 × Fin 3 // p.1 < p.2} = 3 by decide]
      norm_num

end PathUAM.OddMoments
#print axioms PathUAM.OddMoments.corrected_time_moments



#print axioms PathUAM.OddMoments.time_moments_of_density
#print axioms PathUAM.OddMoments.time_moments_of_small_norm
#print axioms PathUAM.OddMoments.five_seven_time_moments
