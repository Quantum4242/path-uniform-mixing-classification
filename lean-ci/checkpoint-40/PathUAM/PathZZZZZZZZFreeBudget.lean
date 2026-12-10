import PathUAM.PathZZZZZZZFreeMoments
import PathUAM.PathPositivity
import Mathlib.Tactic.LinearCombination

noncomputable section
open scoped BigOperators
namespace PathUAM.FreeMoments
open OddMoments LargePrimeGap

/-- The unnormalized independent-circle occupancy counts. -/
def C (m k : ℕ) : ℝ := Q25.ways (List.replicate m (0 : ℤ)) k k

private theorem step0 (m : ℕ) : C (m+1) 0 = 1 * C m 0 := by
  norm_num [C,List.replicate_succ,Q25.ways,Finset.sum_range_succ,Nat.choose]
  <;> ring

theorem count0 (m : ℕ) : C m 0 = 1 := by
  induction m with
  | zero => norm_num [C,Q25.ways]
  | succ m ih =>
    rw [step0,ih]
    push_cast <;> ring

private theorem step1 (m : ℕ) : C (m+1) 1 = 1 * C m 1 + 1 * C m 0 := by
  norm_num [C,List.replicate_succ,Q25.ways,Finset.sum_range_succ,Nat.choose]
  <;> ring

theorem count1 (m : ℕ) : C m 1 = (m:ℝ) := by
  induction m with
  | zero => norm_num [C,Q25.ways]
  | succ m ih =>
    rw [step1,ih,count0]
    push_cast <;> ring

private theorem step2 (m : ℕ) : C (m+1) 2 = 1 * C m 2 + 4 * C m 1 + 1 * C m 0 := by
  norm_num [C,List.replicate_succ,Q25.ways,Finset.sum_range_succ,Nat.choose]
  <;> ring

theorem count2 (m : ℕ) : C m 2 = 2*(m:ℝ)^2-(m:ℝ) := by
  induction m with
  | zero => norm_num [C,Q25.ways]
  | succ m ih =>
    rw [step2,ih,count0,count1]
    push_cast <;> ring

private theorem step3 (m : ℕ) : C (m+1) 3 = 1 * C m 3 + 9 * C m 2 + 9 * C m 1 + 1 * C m 0 := by
  norm_num [C,List.replicate_succ,Q25.ways,Finset.sum_range_succ,Nat.choose]
  <;> ring

theorem count3 (m : ℕ) : C m 3 = 6*(m:ℝ)^3-9*(m:ℝ)^2+4*(m:ℝ) := by
  induction m with
  | zero => norm_num [C,Q25.ways]
  | succ m ih =>
    rw [step3,ih,count0,count1,count2]
    push_cast <;> ring

private theorem step4 (m : ℕ) : C (m+1) 4 = 1 * C m 4 + 16 * C m 3 + 36 * C m 2 + 16 * C m 1 + 1 * C m 0 := by
  norm_num [C,List.replicate_succ,Q25.ways,Finset.sum_range_succ,Nat.choose]
  <;> ring

theorem count4 (m : ℕ) : C m 4 = 24*(m:ℝ)^4-72*(m:ℝ)^3+82*(m:ℝ)^2-33*(m:ℝ) := by
  induction m with
  | zero => norm_num [C,Q25.ways]
  | succ m ih =>
    rw [step4,ih,count0,count1,count2,count3]
    push_cast <;> ring

private theorem step5 (m : ℕ) : C (m+1) 5 = 1 * C m 5 + 25 * C m 4 + 100 * C m 3 + 100 * C m 2 + 25 * C m 1 + 1 * C m 0 := by
  norm_num [C,List.replicate_succ,Q25.ways,Finset.sum_range_succ,Nat.choose]
  <;> ring

theorem count5 (m : ℕ) : C m 5 = 120*(m:ℝ)^5-600*(m:ℝ)^4+1250*(m:ℝ)^3-1225*(m:ℝ)^2+456*(m:ℝ) := by
  induction m with
  | zero => norm_num [C,Q25.ways]
  | succ m ih =>
    rw [step5,ih,count0,count1,count2,count3,count4]
    push_cast <;> ring

def Z (m : ℕ) : ℝ := freeTrialCoeff m 0

def Y (m : ℕ) : ℝ :=
  10000 * freeCoeff m 1 0 - 12000 * freeCoeff m 2 0 + 5000 * freeCoeff m 3 0 -
    840 * freeCoeff m 4 0 + 49 * freeCoeff m 5 0

private theorem mass_eq_C (m k : ℕ) : freeCoeff m k 0 = (m:ℝ)⁻¹^k * C m k :=
  mass_count m k

private theorem Z_formula (m : ℕ) (hm : (m:ℝ) ≠ 0) :
    Z m = (4136*(m:ℝ)^3-968*(m:ℝ)^2+658*(m:ℝ)-1617)/(m:ℝ)^3 := by
  unfold Z freeTrialCoeff
  simp only [mass_eq_C, count0,count1,count2,count3,count4]
  field_simp [hm] <;> ring

private theorem Y_formula (m : ℕ) (hm : (m:ℝ) ≠ 0) :
    Y m = (1720*(m:ℝ)^4-1920*(m:ℝ)^3+12370*(m:ℝ)^2-32305*(m:ℝ)+22344)/(m:ℝ)^4 := by
  unfold Y
  simp only [mass_eq_C, count1,count2,count3,count4,count5]
  field_simp [hm] <;> ring

private theorem trial_difference (m : ℕ) (i j : Fin m) (hij : i ≠ j) :
    ((m:ℝ)-1)*freeTrialCoeff m (unit i-unit j) = Y m - Z m := by
  simp only [freeTrialCoeff,Y,Z]
  linear_combination 10000 * difference_mass 0 i j hij - 12000 * difference_mass 1 i j hij +
    5000 * difference_mass 2 i j hij - 840 * difference_mass 3 i j hij + 49 * difference_mass 4 i j hij

/-- Part I: the independent polynomial moments give a strictly positive budget
for all m≥3, not just the finite cases. -/
theorem independent_budget (m : ℕ) (hm : 3 ≤ m) :
    ∃ T : ℝ, 0 < T ∧
      2 * ∑ x : Target m, |T * pathTarget m x - freeTrialCoeff m (code x)| <
        T - freeTrialCoeff m 0 := by
  have hm3 : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (m:ℝ) ≠ 0 := by linarith
  have hm1 : (m:ℝ)-1 ≠ 0 := by linarith
  let T := 2*(m:ℝ)*(Z m-Y m)/((m:ℝ)-1)
  have gap : T - Z m = (696*(m:ℝ)^3+7704*(m:ℝ)^2-17346*(m:ℝ)+46305)/(m:ℝ)^3 := by
    dsimp only [T]
    rw [Z_formula m hm0,Y_formula m hm0]
    field_simp [hm0,hm1] <;> ring
  have gap_pos : 0 < T-Z m := by
    rw [gap]
    apply div_pos _ (by positivity)
    have h := Positivity.odd0_gap_num (m:ℝ) hm3
    have hc : 0 < 696*(m:ℝ)^3 := by positivity
    linarith
  have Zpos : 0 < Z m := by
    rw [Z_formula m hm0]
    apply div_pos _ (by positivity)
    let x : ℝ := (m:ℝ)-3
    have hx : 0 ≤ x := by dsimp [x]; linarith
    calc
      0 < 4136*x^3+36256*x^2+106522*x+103317 := by positivity
      _ = _ := by dsimp [x]; ring
  have Tpos : 0 < T := by linarith
  refine ⟨T,Tpos,?_⟩
  have hzero (x : Target m) : |T * pathTarget m x - freeTrialCoeff m (code x)| = 0 := by
    rcases x with ⟨⟨i,j⟩,h⟩ | ⟨⟨i,j⟩,h⟩
    · change |T * (-(1/(2*(m:ℝ)))) - freeTrialCoeff m (unit i-unit j)| = 0
      apply abs_eq_zero.mpr
      have he := trial_difference m i j h.ne
      have hd : freeTrialCoeff m (unit i-unit j) = (Y m - Z m)/((m:ℝ)-1) :=
        (eq_div_iff hm1).mpr (by linarith [he])
      rw [hd]
      dsimp only [T]
      field_simp [hm0,hm1] <;> ring
    · change |T * 0 - freeTrialCoeff m (unit i+unit j)| = 0
      simp [ordinary_zero]
  simp only [hzero,Finset.sum_const_zero,mul_zero]
  exact gap_pos

/-- Unconditional UAM for the entire relation-free large-prime family. -/
theorem large_prime_uniform (m : ℕ) (hm : 3 ≤ m)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ 2*m+1 → 11 ≤ p) :
    Walk.UniformAverageMixing (2*m) := by
  obtain ⟨T,hT,hgap⟩ := independent_budget m hm
  exact uniform_of_free_trial_budget m hprime T hT hgap

end PathUAM.FreeMoments
#print axioms PathUAM.FreeMoments.count0
#print axioms PathUAM.FreeMoments.count1
#print axioms PathUAM.FreeMoments.count2
#print axioms PathUAM.FreeMoments.count3
#print axioms PathUAM.FreeMoments.count4
#print axioms PathUAM.FreeMoments.count5
#print axioms PathUAM.FreeMoments.independent_budget
#print axioms PathUAM.FreeMoments.large_prime_uniform
