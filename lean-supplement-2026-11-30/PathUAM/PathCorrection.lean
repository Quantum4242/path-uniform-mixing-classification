import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-! Algebraic part of the Fourier correction in DP, Common reduction.
The linear functional L models integration on a real algebra. Its connection
with Haar integration, and the character orthogonality hypotheses, are separate
formalization obligations. E models evaluation at an arbitrary point. -/

namespace PathUAM.Correction

open scoped BigOperators

variable {ι A : Type*} [Fintype ι] [DecidableEq ι]
  [CommRing A] [Algebra ℝ A]

noncomputable def numerator (L : A →ₗ[ℝ] ℝ) (F : A) (c : ι → A)
    (T : ℝ) (y : ι → ℝ) : A :=
  F + (T - L F) • (1 : A) + ∑ i, (2 * (T * y i - L (F * c i))) • c i

noncomputable def density (L : A →ₗ[ℝ] ℝ) (F : A) (c : ι → A)
    (T : ℝ) (y : ι → ℝ) : A :=
  T⁻¹ • numerator L F c T y

theorem numerator_mass (L : A →ₗ[ℝ] ℝ) (F : A) (c : ι → A)
    (T : ℝ) (y : ι → ℝ) (h1 : L 1 = 1)
    (hz : ∀ i, L (c i) = 0) :
    L (numerator L F c T y) = T := by
  simp [numerator, map_sum, map_smul, smul_eq_mul, h1, hz] <;> ring

theorem numerator_moment (L : A →ₗ[ℝ] ℝ) (F : A) (c : ι → A)
    (T : ℝ) (y : ι → ℝ) (hz : ∀ i, L (c i) = 0)
    (ho : ∀ i j, L (c i * c j) = if i = j then (1 : ℝ) / 2 else 0)
    (j : ι) : L (numerator L F c T y * c j) = T * y j := by
  have hs : (∑ i, (2 * (T * y i - L (F * c i))) * L (c i * c j)) =
      T * y j - L (F * c j) := by
    rw [Finset.sum_eq_single j]
    · rw [ho j j, if_pos rfl]
      ring
    · intro i _ hij
      rw [ho i j, if_neg hij, mul_zero]
    · simp
  unfold numerator
  simp only [add_mul, Finset.sum_mul, smul_mul_assoc, one_mul,
    map_add, map_smul, map_sum, smul_eq_mul, hz, mul_zero, add_zero]
  rw [hs]
  ring

theorem density_mass (L : A →ₗ[ℝ] ℝ) (F : A) (c : ι → A)
    (T : ℝ) (y : ι → ℝ) (hT : 0 < T) (h1 : L 1 = 1)
    (hz : ∀ i, L (c i) = 0) : L (density L F c T y) = 1 := by
  calc
    L (density L F c T y) = T⁻¹ * L (numerator L F c T y) := by
      simp [density, smul_eq_mul]
    _ = 1 := by
      rw [numerator_mass L F c T y h1 hz]
      field_simp [ne_of_gt hT] <;> ring

theorem density_moment (L : A →ₗ[ℝ] ℝ) (F : A) (c : ι → A)
    (T : ℝ) (y : ι → ℝ) (hT : 0 < T) (hz : ∀ i, L (c i) = 0)
    (ho : ∀ i j, L (c i * c j) = if i = j then (1 : ℝ) / 2 else 0)
    (j : ι) : L (density L F c T y * c j) = y j := by
  calc
    L (density L F c T y * c j) = T⁻¹ * L (numerator L F c T y * c j) := by
      simp [density, smul_mul_assoc, smul_eq_mul]
    _ = y j := by
      rw [numerator_moment L F c T y hz ho j]
      field_simp [ne_of_gt hT] <;> ring

/-- Strict positivity at an arbitrary evaluation functional. No positivity or
    multiplicativity of E is assumed beyond the displayed evaluation bounds. -/
theorem density_positive (L E : A →ₗ[ℝ] ℝ) (F : A) (c : ι → A)
    (T : ℝ) (y : ι → ℝ) (hT : 0 < T) (hE : E 1 = 1)
    (hF : 0 ≤ E F) (hc : ∀ i, |E (c i)| ≤ 1)
    (hgap : 2 * (∑ i, |T * y i - L (F * c i)|) < T - L F) :
    0 < E (density L F c T y) := by
  have ht : ∀ i, -(2 * |T * y i - L (F * c i)|) ≤
      2 * (T * y i - L (F * c i)) * E (c i) := by
    intro i
    let d : ℝ := T * y i - L (F * c i)
    change -(2 * |d|) ≤ 2 * d * E (c i)
    have hm : |2 * d * E (c i)| ≤ 2 * |d| := by
      calc
        |2 * d * E (c i)| = 2 * |d| * |E (c i)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
        _ ≤ (2 * |d|) * 1 := mul_le_mul_of_nonneg_left (hc i) (by positivity)
        _ = 2 * |d| := mul_one _
    have hn := neg_abs_le (2 * d * E (c i))
    linarith
  have hs : -(2 * (∑ i, |T * y i - L (F * c i)|)) ≤
      ∑ i, 2 * (T * y i - L (F * c i)) * E (c i) := by
    calc
      _ = ∑ i, -(2 * |T * y i - L (F * c i)|) := by
        rw [Finset.mul_sum, Finset.sum_neg_distrib]
      _ ≤ _ := Finset.sum_le_sum (fun i _ => ht i)
  have he : E (numerator L F c T y) = E F + (T - L F) +
      ∑ i, 2 * (T * y i - L (F * c i)) * E (c i) := by
    simp [numerator, map_sum, map_smul, smul_eq_mul, hE]
  have hp : 0 < E (numerator L F c T y) := by
    rw [he]
    linarith
  calc
    0 < T⁻¹ * E (numerator L F c T y) := mul_pos (inv_pos.mpr hT) hp
    _ = E (density L F c T y) := by simp [density, smul_eq_mul]

/-- Common correction lemma: normalization, exact target moments, and
    strict positivity at each evaluation satisfying the explicit bounds. -/
theorem correction_spec (L E : A →ₗ[ℝ] ℝ) (F : A) (c : ι → A)
    (T : ℝ) (y : ι → ℝ) (hT : 0 < T) (h1 : L 1 = 1)
    (hz : ∀ i, L (c i) = 0)
    (ho : ∀ i j, L (c i * c j) = if i = j then (1 : ℝ) / 2 else 0)
    (hE : E 1 = 1) (hF : 0 ≤ E F) (hc : ∀ i, |E (c i)| ≤ 1)
    (hgap : 2 * (∑ i, |T * y i - L (F * c i)|) < T - L F) :
    L (density L F c T y) = 1 ∧
    (∀ j, L (density L F c T y * c j) = y j) ∧
    0 < E (density L F c T y) :=
  ⟨density_mass L F c T y hT h1 hz,
    density_moment L F c T y hT hz ho,
    density_positive L E F c T y hT hE hF hc hgap⟩

#print axioms numerator_mass
#print axioms numerator_moment
#print axioms density_mass
#print axioms density_moment
#print axioms density_positive
#print axioms correction_spec

end PathUAM.Correction
