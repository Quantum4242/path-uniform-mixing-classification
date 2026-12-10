import PathUAM.PathZZZZZZZZZZZFastOccupancy
import Mathlib.Tactic.LinearCombination

/-! Exact q=35 Fourier correction, on the full certified relation ball.
Only integer arithmetic is used to evaluate the remaining error budget. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.Q35
open OddMoments LargePrimeGap FreeMoments FastOccupancy

/-- A row of the occupancy recurrence contains at most one admissible
negative occupation. Eliminate the inner enumeration before evaluating. -/
private theorem occupancy_row (d : ℤ) (a n : ℕ) (f : ℕ → ℕ) :
    (∑ b ∈ Finset.range (n+1), if d+(a:ℤ)-(b:ℤ)=0 then f b else 0) =
      if 0 ≤ d+(a:ℤ) ∧ (d+(a:ℤ)).toNat ≤ n then f (d+(a:ℤ)).toNat else 0 := by
  by_cases h : 0 ≤ d+(a:ℤ) ∧ (d+(a:ℤ)).toNat ≤ n
  · rw [if_pos h]
    have hcast : ((d+(a:ℤ)).toNat:ℤ) = d+(a:ℤ) := Int.toNat_of_nonneg h.1
    have hmem : (d+(a:ℤ)).toNat ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
    calc
      _ = (if d+(a:ℤ)-((d+(a:ℤ)).toNat:ℤ)=0 then f (d+(a:ℤ)).toNat else 0) := by
        apply Finset.sum_eq_single (d+(a:ℤ)).toNat
        · intro b hb hne
          have hz : d+(a:ℤ)-(b:ℤ) ≠ 0 := by
            intro he
            apply hne
            omega
          rw [if_neg hz]
        · intro hn
          exact False.elim (hn hmem)
      _ = f (d+(a:ℤ)).toNat := if_pos (by omega)
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro b hb
    have hb' : b < n+1 := Finset.mem_range.mp hb
    have hz : d+(a:ℤ)-(b:ℤ) ≠ 0 := by
      intro he
      apply h
      have hn : 0 ≤ d+(a:ℤ) := by omega
      have hcast : ((d+(a:ℤ)).toNat:ℤ) = d+(a:ℤ) := Int.toNat_of_nonneg hn
      exact ⟨hn,by omega⟩
    rw [if_neg hz]

/-- The same exact recurrence, with a single occupation loop and the
original weight/charge guard. No change to the Fourier polynomial. -/
private def singleWays : List ℤ → ℕ → ℕ → ℕ
  | [],p,n => if p=0 ∧ n=0 then 1 else 0
  | d::l,p,n => if viable (d::l) p n then
      ∑ a ∈ Finset.range (p+1),
        if 0 ≤ d+(a:ℤ) ∧ (d+(a:ℤ)).toNat ≤ n then
          p.choose a * n.choose (d+(a:ℤ)).toNat * singleWays l (p-a) (n-(d+(a:ℤ)).toNat)
        else 0
      else 0

private theorem singleWays_eq (l : List ℤ) (p n : ℕ) : singleWays l p n = Q25.ways l p n := by
  induction l generalizing p n with
  | nil => rfl
  | cons d l ih =>
    by_cases h : viable (d::l) p n
    · rw [singleWays,if_pos h,Q25.ways]
      apply Finset.sum_congr rfl
      intro a ha
      rw [occupancy_row d a n (fun b => p.choose a*n.choose b*Q25.ways l (p-a) (n-b))]
      simp only [ih]
    · rw [singleWays,if_neg h,ways_zero _ _ _ h]

/-- The independent coefficient with common denominator 17^4. -/
def scaledFree (v : Vec) : ℤ :=
  10000*17^4*(singleWays (List.ofFn v) 0 0 : ℤ)-
    12000*17^3*(singleWays (List.ofFn v) 1 1 : ℤ)+
    5000*17^2*(singleWays (List.ofFn v) 2 2 : ℤ)-
    840*17*(singleWays (List.ofFn v) 3 3 : ℤ)+49*(singleWays (List.ofFn v) 4 4 : ℤ)

theorem free_scaled (v : Vec) : freeTrialCoeff 17 v = (scaledFree v : ℝ)/17^4 := by
  simp only [freeTrialCoeff,coeff_eq_ways,scaledFree,singleWays_eq]
  push_cast
  ring

#print axioms PathUAM.Q35.free_scaled

/-- The contribution of the nonzero spectral relations. -/
def errorScaled (v : Vec) : ℤ := ∑ c ∈ relations.erase 0, scaledFree (v-c)

theorem error_eq (v : Vec) (hv : weight v ≤ 2) :
    trialCoeff 17 v-freeTrialCoeff 17 v = (errorScaled v : ℝ)/17^4 := by
  have h0 : (0 : Vec) ∈ relations :=
    (relation_iff_mem 0 (by simp [weight])).mp (by simp [Phase.freq])
  rw [trial_sum v hv, ← Finset.sum_erase_add relations (fun c => freeTrialCoeff 17 (v-c)) h0]
  simp only [sub_zero,add_sub_cancel_right]
  simp only [errorScaled,Int.cast_sum,Finset.sum_div,free_scaled]

#print axioms PathUAM.Q35.error_eq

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

#print axioms PathUAM.Q35.base_targets

/-- The exact absolute error, scaled to an integer. -/
def totalError : ℕ := (errorScaled 0).natAbs + 2*∑ x : Target 17, (errorScaled (code x)).natAbs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem total_error_exact : totalError = 31239432 := by decide +kernel

#print axioms PathUAM.Q35.total_error_exact

private theorem abs_int_cast (x : ℤ) : |(x : ℝ)| = (x.natAbs : ℝ) := by
  by_cases h : 0 ≤ x
  · have hx : 0 ≤ (x : ℝ) := by exact_mod_cast h
    rw [abs_of_nonneg hx]
    have hz : (x.natAbs : ℤ) = x := Int.natAbs_of_nonneg h
    have hc := congrArg (fun z : ℤ => (z : ℝ)) hz.symm
    simpa only [Int.cast_natCast] using hc
  · have hx : (x : ℝ) ≤ 0 := by exact_mod_cast (show x ≤ 0 by omega)
    rw [abs_of_nonpos hx]
    have hz : (x.natAbs : ℤ) = -x := Int.ofNat_natAbs_of_nonpos (show x ≤ 0 by omega)
    have hc := congrArg (fun z : ℤ => (z : ℝ)) hz.symm
    simpa only [Int.cast_neg,Int.cast_natCast] using hc

/-- The error is measured on the actual phase group, not an independent torus. -/
theorem exact_error : |trialCoeff 17 0-freeTrialCoeff 17 0| +
    2*∑ x : Target 17, |trialCoeff 17 (code x)-freeTrialCoeff 17 (code x)| = (31239432:ℝ)/83521 := by
  rw [error_eq 0 (by simp [weight])]
  have he (x : Target 17) := error_eq (code x) (code_weight x)
  simp_rw [he,abs_div,abs_of_pos (show (0:ℝ)<17^4 by norm_num),abs_int_cast,← Finset.sum_div]
  have hs : (totalError : ℝ) = (31239432:ℝ) := by exact_mod_cast total_error_exact
  simp only [totalError,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum] at hs
  linarith [hs]

#print axioms PathUAM.Q35.exact_error

/-- The full q=35 positive Fourier construction yields physical UAM. -/
theorem uniform_thirty_four : Walk.UniformAverageMixing 34 := by
  apply RelationCorrection.uniform_of_error 17 (by decide) T (by norm_num [T]) base_targets
  rw [exact_error,show freeTrialCoeff 17 0 = Z 17 from rfl,mass_Z]
  norm_num [T]

#print axioms PathUAM.Q35.uniform_thirty_four

end PathUAM.Q35
