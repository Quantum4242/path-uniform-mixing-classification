import PathUAM.PathZZZZZZZZFreeBudget

/-! Finite relation corrections for Part I. The actual moment recursion
is expressed as a finite sum of independent-lattice moments. A bounded
relation inventory, rather than any assumption of torus independence,
is sufficient. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.RelationCorrection
open OddMoments LargePrimeGap
abbrev Vec (m : ℕ) := Fin m → ℤ
variable {m : ℕ}

private theorem weight_add (v w : Vec m) : weight (v+w) ≤ weight v + weight w := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => Int.natAbs_add_le (v i) (w i))
  rw [Finset.sum_add_distrib] at h
  exact h

private theorem weight_diff (i j : Fin m) : weight (unit i-unit j) ≤ 2 := by
  have one (i : Fin m) : weight (unit i) = 1 := by simp [weight,unit,apply_ite Int.natAbs]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun k _ => Int.natAbs_sub_le (unit i k) (unit j k))
  rw [Finset.sum_add_distrib] at h
  exact h.trans_eq (by change weight (unit i) + weight (unit j) = 2; rw [one,one])

private theorem coeff_neg (k : ℕ) (v : Vec m) : coeff m k (-v) = coeff m k v := by
  cases k with
  | zero =>
    have hf : Phase.freq (energy m) (-v) = -Phase.freq (energy m) v := by
      simp only [Phase.freq,Pi.neg_apply,Int.cast_neg,neg_mul,Finset.sum_neg_distrib]
    by_cases h : Phase.freq (energy m) v = 0
    · have hn : Phase.freq (energy m) (-v) = 0 := by rw [hf,h,neg_zero]
      simp only [coeff,if_pos h,if_pos hn]
    · have hn : Phase.freq (energy m) (-v) ≠ 0 := by
        intro hn0
        apply h
        rw [hf] at hn0
        have he := congrArg (fun x : ℝ => -x) hn0
        simpa only [neg_neg,neg_zero] using he
      simp only [coeff,if_neg h,if_neg hn]
  | succ k =>
    simp only [coeff]
    apply congrArg (fun a : ℝ => (m:ℝ)⁻¹ * a)
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [show unit i-unit j+(-v) = unit i-unit j-v by abel,
      show unit i-unit j-(-v) = unit i-unit j+v by abel]
    ring

private theorem free_neg (k : ℕ) (v : Vec m) : freeCoeff m k (-v) = freeCoeff m k v := by
  cases k with
  | zero => simp [freeCoeff,neg_eq_zero]
  | succ k =>
    simp only [freeCoeff]
    apply congrArg (fun a : ℝ => (m:ℝ)⁻¹ * a)
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [show unit i-unit j+(-v) = unit i-unit j-v by abel,
      show unit i-unit j-(-v) = unit i-unit j+v by abel]
    ring

private theorem collapse (f : Vec m → ℝ) (hf : ∀ v, f (-v) = f v) (v : Vec m) :
    (∑ i : Fin m, ∑ j : Fin m, (1/2:ℝ) * (f (unit i-unit j+v) + f (unit i-unit j-v))) =
      ∑ i : Fin m, ∑ j : Fin m, f (v+(unit i-unit j)) := by
  have h (i j : Fin m) : f (unit i-unit j-v) = f (v+(unit j-unit i)) := by
    rw [show unit i-unit j-v = -(v+(unit j-unit i)) by abel,hf]
  simp_rw [h,show ∀ i j : Fin m, unit i-unit j+v = v+(unit i-unit j) from fun _ _ => add_comm ..]
  simp only [mul_add,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [show (∑ i : Fin m,∑ j : Fin m,f (v+(unit j-unit i))) =
    ∑ i : Fin m,∑ j : Fin m,f (v+(unit i-unit j)) from Finset.sum_comm]
  ring

theorem coeff_step (k : ℕ) (v : Vec m) : coeff m (k+1) v =
    (m:ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, coeff m k (v+(unit i-unit j)) := by
  rw [coeff,collapse _ (coeff_neg k)]

theorem free_step (k : ℕ) (v : Vec m) : freeCoeff m (k+1) v =
    (m:ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, freeCoeff m k (v+(unit i-unit j)) := by
  rw [freeCoeff,collapse _ (free_neg k)]

/-- The exact Fourier convolution identity on a certified finite relation
ball. It needs neither an infinite lattice sum nor an assumption that the
entire relation lattice is finite. -/
theorem coeff_relation_sum (S : Finset (Vec m)) (B : ℕ)
    (hS : ∀ v : Vec m, weight v ≤ B → (Phase.freq (energy m) v = 0 ↔ v ∈ S))
    (k : ℕ) (v : Vec m) (hb : weight v + 2*k ≤ B) :
    coeff m k v = ∑ c ∈ S, freeCoeff m k (v-c) := by
  classical
  induction k generalizing v with
  | zero =>
    simp only [coeff,freeCoeff,sub_eq_zero,hS v (by omega)]
    by_cases h : v ∈ S
    · rw [if_pos h,Finset.sum_eq_single v]
      · simp
      · intro c _ hc; simp [Ne.symm hc]
      · intro hn; exact False.elim (hn h)
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro c hc
      have hn : v ≠ c := fun he => h (he.symm ▸ hc)
      simp [hn]
  | succ k ih =>
    have step (i j : Fin m) :
        coeff m k (v+(unit i-unit j)) = ∑ c ∈ S, freeCoeff m k ((v+(unit i-unit j))-c) := by
      apply ih
      have h1 := weight_add v (unit i-unit j)
      have h2 := weight_diff i j
      omega
    rw [coeff_step]
    simp_rw [step,free_step]
    calc
      _ = (m:ℝ)⁻¹ * (∑ i : Fin m, ∑ c ∈ S, ∑ j : Fin m,
          freeCoeff m k ((v+(unit i-unit j))-c)) := by
        congr 1
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = (m:ℝ)⁻¹ * (∑ c ∈ S, ∑ i : Fin m, ∑ j : Fin m,
          freeCoeff m k ((v+(unit i-unit j))-c)) := by rw [Finset.sum_comm]
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro c _
        congr 1
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        rw [show (v+(unit i-unit j))-c = (v-c)+(unit i-unit j) by abel]

/-- Apply the relation correction to the original polynomial, not a
replacement trial density. -/
theorem trial_relation_sum (S : Finset (Vec m))
    (hS : ∀ v : Vec m, weight v ≤ 10 → (Phase.freq (energy m) v = 0 ↔ v ∈ S))
    (v : Vec m) (hv : weight v ≤ 2) :
    trialCoeff m v = ∑ c ∈ S, freeTrialCoeff m (v-c) := by
  unfold trialCoeff freeTrialCoeff
  rw [coeff_relation_sum S 10 hS 0 v (by omega),
    coeff_relation_sum S 10 hS 1 v (by omega),
    coeff_relation_sum S 10 hS 2 v (by omega),
    coeff_relation_sum S 10 hS 3 v (by omega),
    coeff_relation_sum S 10 hS 4 v (by omega)]
  simp only [Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib]

/-- A direct error-budget bridge. The independent target identities
and strict inequality must still be proved, and the actual path criterion
is the existing audited theorem. -/
theorem uniform_of_error (m : ℕ) (h3 : ¬ 3 ∣ 2*m+1) (T : ℝ) (hT : 0 < T)
    (hbase : ∀ x : Target m, T*pathTarget m x = freeTrialCoeff m (code x))
    (hgap : |trialCoeff m 0 - freeTrialCoeff m 0| +
      2 * ∑ x : Target m, |trialCoeff m (code x)-freeTrialCoeff m (code x)| <
      T - freeTrialCoeff m 0) : Walk.UniformAverageMixing (2*m) := by
  apply OddSpectrum.uniform_of_trial_budget m h3 T hT
  have h (x : Target m) : |T * pathTarget m x - trialCoeff m (code x)| =
      |trialCoeff m (code x)-freeTrialCoeff m (code x)| := by
    rw [hbase,abs_sub_comm]
  simp_rw [h]
  have hm := le_abs_self (trialCoeff m 0-freeTrialCoeff m 0)
  linarith

end PathUAM.RelationCorrection
#print axioms PathUAM.RelationCorrection.coeff_step
#print axioms PathUAM.RelationCorrection.free_step
#print axioms PathUAM.RelationCorrection.coeff_relation_sum
#print axioms PathUAM.RelationCorrection.trial_relation_sum
#print axioms PathUAM.RelationCorrection.uniform_of_error
