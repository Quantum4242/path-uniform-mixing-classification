import PathUAM.PathZZZZZZZZZZZFastOccupancy
import Mathlib.Tactic.LinearCombination

/-! Exact q=35 Fourier correction, on the full certified relation ball.
Only integer arithmetic is used to evaluate the remaining error budget. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.Q35
open OddMoments LargePrimeGap FreeMoments FastOccupancy

/-- The independent coefficient with common denominator 17^4. -/
def scaledFree (v : Vec) : ℤ :=
  10000*17^4*(fastWays (List.ofFn v) 0 0 : ℤ)-
    12000*17^3*(fastWays (List.ofFn v) 1 1 : ℤ)+
    5000*17^2*(fastWays (List.ofFn v) 2 2 : ℤ)-
    840*17*(fastWays (List.ofFn v) 3 3 : ℤ)+49*(fastWays (List.ofFn v) 4 4 : ℤ)

theorem free_scaled (v : Vec) : freeTrialCoeff 17 v = (scaledFree v : ℝ)/17^4 := by
  simp only [freeTrialCoeff,coeff_eq_ways,scaledFree,fastWays_eq]
  push_cast
  ring

/-- The contribution of the nonzero spectral relations. -/
def errorScaled (v : Vec) : ℤ := ∑ c ∈ relations.erase 0, scaledFree (v-c)

theorem error_eq (v : Vec) (hv : weight v ≤ 2) :
    trialCoeff 17 v-freeTrialCoeff 17 v = (errorScaled v : ℝ)/17^4 := by
  have h0 : (0 : Vec) ∈ relations :=
    (relation_iff_mem 0 (by simp [weight])).mp (by simp [Phase.freq])
  rw [trial_sum v hv, ← Finset.sum_erase_add relations (fun c => freeTrialCoeff 17 (v-c)) h0]
  simp only [sub_zero,add_sub_cancel_right]
  simp only [errorScaled,Int.cast_sum,Finset.sum_div,free_scaled]

private def T : ℝ := 25447312/4913

private theorem mass (k : ℕ) : freeCoeff 17 k 0 = (17:ℝ)⁻¹^k * FreeMoments.C 17 k := mass_count 17 k

private theorem mass_Z : Z 17 = 20049985/4913 := by
  norm_num [Z,freeTrialCoeff,mass,count0,count1,count2,count3,count4]

private theorem mass_Y : Y 17 = 137271249/83521 := by
  norm_num [Y,mass,count1,count2,count3,count4,count5]

/-- The independent targets at the normalization used in the manuscript. -/
theorem base_targets (x : Target 17) : T*pathTarget 17 x = freeTrialCoeff 17 (code x) := by
  rcases x with ⟨⟨i,j⟩,h⟩ | ⟨⟨i,j⟩,h⟩
  · change T*(-(1/(2*(17:ℝ)))) = freeTrialCoeff 17 (unit i-unit j)
    have he : ((17:ℝ)-1)*freeTrialCoeff 17 (unit i-unit j) = Y 17 - Z 17 := by
      simp only [freeTrialCoeff,Y,Z]
      linear_combination 10000 * difference_mass 0 i j h.ne - 12000 * difference_mass 1 i j h.ne +
        5000 * difference_mass 2 i j h.ne - 840 * difference_mass 3 i j h.ne + 49 * difference_mass 4 i j h.ne
    rw [mass_Y,mass_Z] at he
    norm_num [T] at he ⊢
    linarith
  · change T*0 = freeTrialCoeff 17 (unit i+unit j)
    simp [FreeMoments.ordinary_zero]

/-- The exact absolute error, scaled to an integer. -/
def totalError : ℕ := (errorScaled 0).natAbs + 2*∑ x : Target 17, (errorScaled (code x)).natAbs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem total_error_exact : totalError = 31239432 := by decide +kernel

private theorem abs_int_cast (x : ℤ) : |(x : ℝ)| = (x.natAbs : ℝ) := by
  by_cases h : 0 ≤ x
  · have hx : 0 ≤ (x : ℝ) := by exact_mod_cast h
    rw [abs_of_nonneg hx]
    exact_mod_cast (Int.natAbs_of_nonneg h).symm
  · have hx : (x : ℝ) ≤ 0 := by exact_mod_cast (show x ≤ 0 by omega)
    rw [abs_of_nonpos hx]
    exact_mod_cast (Int.ofNat_natAbs_of_nonpos (show x ≤ 0 by omega)).symm

/-- The error is measured on the actual phase group, not an independent torus. -/
theorem exact_error : |trialCoeff 17 0-freeTrialCoeff 17 0| +
    2*∑ x : Target 17, |trialCoeff 17 (code x)-freeTrialCoeff 17 (code x)| = (31239432:ℝ)/83521 := by
  rw [error_eq 0 (by simp [weight])]
  have he (x : Target 17) := error_eq (code x) (code_weight x)
  simp_rw [he,abs_div,abs_of_pos (show (0:ℝ)<17^4 by norm_num),abs_int_cast,← Finset.sum_div]
  have hs : (totalError : ℝ) = (31239432:ℝ) := by exact_mod_cast total_error_exact
  simp only [totalError,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum] at hs
  linarith [hs]

/-- The full q=35 positive Fourier construction yields physical UAM. -/
theorem uniform_thirty_four : Walk.UniformAverageMixing 34 := by
  apply RelationCorrection.uniform_of_error 17 (by decide) T (by norm_num [T]) base_targets
  rw [exact_error,show freeTrialCoeff 17 0 = Z 17 from rfl,mass_Z]
  norm_num [T]

end PathUAM.Q35
#print axioms PathUAM.Q35.free_scaled
#print axioms PathUAM.Q35.error_eq
#print axioms PathUAM.Q35.base_targets
#print axioms PathUAM.Q35.total_error_exact
#print axioms PathUAM.Q35.exact_error
#print axioms PathUAM.Q35.uniform_thirty_four
