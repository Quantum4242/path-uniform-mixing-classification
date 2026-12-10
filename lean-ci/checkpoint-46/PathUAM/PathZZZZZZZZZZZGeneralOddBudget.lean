import PathUAM.PathZZZZZZZZZRelationCorrection
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination

/-! Part I of the manuscript: universal normalization and triangle estimate.
The remaining obligations are the actual relation inventory and its cost bound. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.GeneralOddBudget
open OddMoments LargePrimeGap FreeMoments RelationCorrection

/-- The unnormalized target mass of the independent-circle construction. -/
def normalizer (m : ℕ) : ℝ := 2*(m:ℝ)*(Z m-Y m)/((m:ℝ)-1)

private theorem mass_eq (m k : ℕ) : freeCoeff m k 0 = (m:ℝ)⁻¹^k * FreeMoments.C m k := mass_count m k

private theorem Z_formula (m : ℕ) (hm : (m:ℝ) ≠ 0) :
    Z m = (4136*(m:ℝ)^3-968*(m:ℝ)^2+658*(m:ℝ)-1617)/(m:ℝ)^3 := by
  unfold Z freeTrialCoeff
  simp only [mass_eq, count0,count1,count2,count3,count4]
  field_simp [hm] <;> ring

private theorem Y_formula (m : ℕ) (hm : (m:ℝ) ≠ 0) :
    Y m = (1720*(m:ℝ)^4-1920*(m:ℝ)^3+12370*(m:ℝ)^2-32305*(m:ℝ)+22344)/(m:ℝ)^4 := by
  unfold Y
  simp only [mass_eq, count1,count2,count3,count4,count5]
  field_simp [hm] <;> ring

private theorem trial_difference (m : ℕ) (i j : Fin m) (hij : i ≠ j) :
    ((m:ℝ)-1)*freeTrialCoeff m (unit i-unit j) = Y m - Z m := by
  simp only [freeTrialCoeff,Y,Z]
  linear_combination 10000 * difference_mass 0 i j hij - 12000 * difference_mass 1 i j hij +
    5000 * difference_mass 2 i j hij - 840 * difference_mass 3 i j hij + 49 * difference_mass 4 i j hij

theorem normalizer_targets (m : ℕ) (hm : 3 ≤ m) (x : Target m) :
    normalizer m * pathTarget m x = freeTrialCoeff m (code x) := by
  have hm3 : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (m:ℝ) ≠ 0 := by linarith
  have hm1 : (m:ℝ)-1 ≠ 0 := by linarith
  rcases x with ⟨⟨i,j⟩,h⟩ | ⟨⟨i,j⟩,h⟩
  · change normalizer m * (-(1/(2*(m:ℝ)))) = freeTrialCoeff m (unit i-unit j)
    have he := trial_difference m i j h.ne
    have hd : freeTrialCoeff m (unit i-unit j) = (Y m - Z m)/((m:ℝ)-1) :=
      (eq_div_iff hm1).mpr (by linarith [he])
    rw [hd]
    unfold normalizer
    field_simp [hm0,hm1] <;> ring
  · change normalizer m * 0 = freeTrialCoeff m (unit i+unit j)
    simp [FreeMoments.ordinary_zero]

/-- The available strict slack in Part I is greater than 696. -/
theorem normalizer_slack (m : ℕ) (hm : 3 ≤ m) :
    (696:ℝ) < normalizer m-freeTrialCoeff m 0 := by
  have hm3 : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (m:ℝ) ≠ 0 := by linarith
  have hm1 : (m:ℝ)-1 ≠ 0 := by linarith
  have hg : normalizer m - Z m = 696 + (7704*(m:ℝ)^2-17346*(m:ℝ)+46305)/(m:ℝ)^3 := by
    unfold normalizer
    rw [Z_formula m hm0,Y_formula m hm0]
    field_simp [hm0,hm1] <;> ring
  change 696 < normalizer m-Z m
  rw [hg]
  have hp := div_pos (Positivity.odd0_gap_num (m:ℝ) hm3) (show 0 < (m:ℝ)^3 by positivity)
  linarith

theorem normalizer_pos (m : ℕ) (hm : 3 ≤ m) : 0 < normalizer m := by
  have hm3 : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (m:ℝ) ≠ 0 := by linarith
  have hz : 0 < Z m := by
    rw [Z_formula m hm0]
    apply div_pos _ (by positivity)
    let x : ℝ := (m:ℝ)-3
    have hx : 0 ≤ x := by dsimp [x]; linarith
    calc
      0 < 4136*x^3+36256*x^2+106522*x+103317 := by positivity
      _ = _ := by dsimp [x]; ring
  have hs := normalizer_slack m hm
  change 696 < normalizer m-Z m at hs
  linarith

/-- Per-relation cost in the triangle inequality of Part I, section 4. -/
def relationCost (m : ℕ) (c : Fin m → ℤ) : ℝ :=
  |freeTrialCoeff m (0-c)| + 2*∑ x : Target m, |freeTrialCoeff m (code x-c)|

theorem total_error_le (m : ℕ) (S : Finset (Fin m → ℤ))
    (hS : ∀ v : Fin m → ℤ, weight v ≤ 10 → (Phase.freq (energy m) v=0 ↔ v ∈ S)) :
    |trialCoeff m 0-freeTrialCoeff m 0| +
      2*∑ x : Target m, |trialCoeff m (code x)-freeTrialCoeff m (code x)| ≤
      ∑ c ∈ S.erase 0, relationCost m c := by
  classical
  have h0 : (0 : Fin m → ℤ) ∈ S := (hS 0 (by simp [weight])).mp (by simp [Phase.freq])
  have he (v : Fin m → ℤ) (hv : weight v ≤ 2) :
      trialCoeff m v-freeTrialCoeff m v = ∑ c ∈ S.erase 0, freeTrialCoeff m (v-c) := by
    rw [trial_relation_sum S hS v hv,← Finset.sum_erase_add S (fun c => freeTrialCoeff m (v-c)) h0]
    simp
  have ht (v : Fin m → ℤ) (hv : weight v ≤ 2) :
      |trialCoeff m v-freeTrialCoeff m v| ≤ ∑ c ∈ S.erase 0, |freeTrialCoeff m (v-c)| := by
    rw [he v hv]
    exact Finset.abs_sum_le_sum_abs _ _
  have hm := ht 0 (by simp [weight])
  have hx : (∑ x : Target m, |trialCoeff m (code x)-freeTrialCoeff m (code x)|) ≤
      ∑ x : Target m, ∑ c ∈ S.erase 0, |freeTrialCoeff m (code x-c)| :=
    Finset.sum_le_sum (fun x _ => ht (code x) (code_weight x))
  calc
    _ ≤ (∑ c ∈ S.erase 0, |freeTrialCoeff m (0-c)|) +
        2*∑ x : Target m, ∑ c ∈ S.erase 0, |freeTrialCoeff m (code x-c)| := by linarith
    _ = _ := by
      have hc : (∑ x : Target m, ∑ c ∈ S.erase 0, |freeTrialCoeff m (code x-c)|) =
          ∑ c ∈ S.erase 0, ∑ x : Target m, |freeTrialCoeff m (code x-c)| := Finset.sum_comm
      rw [hc]
      simp only [relationCost,Finset.sum_add_distrib,← Finset.mul_sum]

/-- The analytical relation classification needs only to bound the total cost
by 696; all normalization, correction and physical readout steps are explicit. -/
theorem uniform_of_relation_cost (m : ℕ) (hm : 3 ≤ m) (h3 : ¬ 3 ∣ 2*m+1)
    (S : Finset (Fin m → ℤ))
    (hS : ∀ v : Fin m → ℤ, weight v ≤ 10 → (Phase.freq (energy m) v=0 ↔ v ∈ S))
    (hcost : (∑ c ∈ S.erase 0, relationCost m c) ≤ 696) : Walk.UniformAverageMixing (2*m) := by
  apply uniform_of_error m h3 (normalizer m) (normalizer_pos m hm) (normalizer_targets m hm)
  have he := total_error_le m S hS
  have hs := normalizer_slack m hm
  linarith

end PathUAM.GeneralOddBudget
#print axioms PathUAM.GeneralOddBudget.normalizer_targets
#print axioms PathUAM.GeneralOddBudget.normalizer_slack
#print axioms PathUAM.GeneralOddBudget.normalizer_pos
#print axioms PathUAM.GeneralOddBudget.total_error_le
#print axioms PathUAM.GeneralOddBudget.uniform_of_relation_cost
