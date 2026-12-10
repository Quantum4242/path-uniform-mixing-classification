import PathUAM.PathZZZZZZZZZZZZZZOccupancyBound

/-! DP I §4: exact cancellation of the two units of a target character.
The counts are on the oriented target space, not on all signed vectors. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.TargetCancellation
open OddMoments LargePrimeGap FreeMoments OddSupport OccupancyBound GeneralOddBudget
variable {m : ℕ}

def posHit (z : ℤ) : ℕ := if 0 < z then 1 else 0

def negHit (z : ℤ) : ℕ := if z < 0 then 1 else 0

private theorem posHit_le (z : ℤ) : posHit z ≤ 1 := by
  unfold posHit; split <;> omega

private theorem negHit_le (z : ℤ) : negHit z ≤ 1 := by
  unfold negHit; split <;> omega

private theorem abs_sub_step (z : ℤ) :
    (z-1).natAbs + 2*posHit z = z.natAbs+1 := by
  by_cases h : 0 < z
  · have h1 := Int.natAbs_of_nonneg (show 0 ≤ z-1 by omega)
    have h2 := Int.natAbs_of_nonneg (show 0 ≤ z by omega)
    simp only [posHit,if_pos h]
    omega
  · have h1 := Int.ofNat_natAbs_of_nonpos (show z-1 ≤ 0 by omega)
    have h2 := Int.ofNat_natAbs_of_nonpos (show z ≤ 0 by omega)
    simp only [posHit,if_neg h]
    omega

private theorem abs_add_step (z : ℤ) :
    (z+1).natAbs + 2*negHit z = z.natAbs+1 := by
  by_cases h : z < 0
  · have h1 := Int.ofNat_natAbs_of_nonpos (show z+1 ≤ 0 by omega)
    have h2 := Int.ofNat_natAbs_of_nonpos (show z ≤ 0 by omega)
    simp only [negHit,if_pos h]
    omega
  · have h1 := Int.natAbs_of_nonneg (show 0 ≤ z+1 by omega)
    have h2 := Int.natAbs_of_nonneg (show 0 ≤ z by omega)
    simp only [negHit,if_neg h]
    omega

/-- The first unit of a target reduces the length precisely at positive coefficients. -/
theorem weight_sub_unit (c : Fin m → ℤ) (i : Fin m) :
    weight (c-unit i) + 2*posHit (c i) = weight c+1 := by
  classical
  have h (j : Fin m) : (c j-unit i j).natAbs + (if j=i then 2*posHit (c i) else 0) =
      (c j).natAbs + (if j=i then 1 else 0) := by
    by_cases e : j=i
    · subst j; simpa [unit] using abs_sub_step (c i)
    · simp [unit,e]
  have H : (∑ j : Fin m, ((c j-unit i j).natAbs + (if j=i then 2*posHit (c i) else 0))) =
      ∑ j : Fin m, ((c j).natAbs + (if j=i then 1 else 0)) :=
    Finset.sum_congr rfl (fun j _ => h j)
  simp only [Finset.sum_add_distrib] at H
  simpa [weight,Pi.sub_apply] using H

/-- Adding one unit reduces the length precisely at negative coefficients. -/
theorem weight_add_unit (c : Fin m → ℤ) (i : Fin m) :
    weight (c+unit i) + 2*negHit (c i) = weight c+1 := by
  classical
  have h (j : Fin m) : (c j+unit i j).natAbs + (if j=i then 2*negHit (c i) else 0) =
      (c j).natAbs + (if j=i then 1 else 0) := by
    by_cases e : j=i
    · subst j; simpa [unit] using abs_add_step (c i)
    · simp [unit,e]
  have H : (∑ j : Fin m, ((c j+unit i j).natAbs + (if j=i then 2*negHit (c i) else 0))) =
      ∑ j : Fin m, ((c j).natAbs + (if j=i then 1 else 0)) :=
    Finset.sum_congr rfl (fun j _ => h j)
  simp only [Finset.sum_add_distrib] at H
  simpa [weight,Pi.add_apply] using H

/-- Count cancellations sequentially, including the repeated positive coordinate. -/
def hits (c : Fin m → ℤ) : Target m → ℕ
  | .inl ⟨(i,j),_⟩ => posHit (c i) + negHit ((c-unit i) j)
  | .inr ⟨(i,j),_⟩ => posHit (c i) + posHit ((c-unit i) j)

theorem hits_le_two (c : Fin m → ℤ) (x : Target m) : hits c x ≤ 2 := by
  rcases x with ⟨⟨i,j⟩,h⟩ | ⟨⟨i,j⟩,h⟩
  · exact Nat.add_le_add (posHit_le _) (negHit_le _)
  · exact Nat.add_le_add (posHit_le _) (posHit_le _)

/-- Exact distance formula for every oriented target. -/
theorem residual_hits (c : Fin m → ℤ) (x : Target m) :
    weight (code x-c) + 2*hits c x = weight c+2 := by
  have hn (v : Fin m → ℤ) : weight (-v) = weight v := by simp [weight,Pi.neg_apply]
  rw [show code x-c = -(c-code x) by abel,hn]
  rcases x with ⟨⟨i,j⟩,h⟩ | ⟨⟨i,j⟩,h⟩
  · change weight (c-(unit i-unit j)) + 2*(posHit (c i)+negHit ((c-unit i) j)) = weight c+2
    rw [show c-(unit i-unit j) = c-unit i+unit j by abel]
    have H1 := weight_sub_unit c i
    have H2 := weight_add_unit (c-unit i) j
    omega
  · change weight (c-(unit i+unit j)) + 2*(posHit (c i)+posHit ((c-unit i) j)) = weight c+2
    rw [show c-(unit i+unit j) = c-unit i-unit j by abel]
    have H1 := weight_sub_unit c i
    have H2 := weight_sub_unit (c-unit i) j
    omega

/-- Full cancellation for an oriented difference requires one positive and one negative entry. -/
theorem diff_two_iff (c : Fin m → ℤ) (i j : Fin m) (h : i < j) :
    hits c (Sum.inl ⟨(i,j),h⟩) = 2 ↔ 0 < c i ∧ c j < 0 := by
  have hij : j ≠ i := Ne.symm h.ne
  simp only [hits,Pi.sub_apply,unit,if_neg hij,sub_zero,posHit,negHit]
  by_cases hi : 0 < c i <;> by_cases hj : c j < 0 <;> simp [hi,hj]

/-- Full cancellation for a sum of different coordinates requires two positive entries. -/
theorem sum_two_iff (c : Fin m → ℤ) (i j : Fin m) (h : i ≤ j) (hne : i ≠ j) :
    hits c (Sum.inr ⟨(i,j),h⟩) = 2 ↔ 0 < c i ∧ 0 < c j := by
  simp only [hits,Pi.sub_apply,unit,if_neg (Ne.symm hne),sub_zero,posHit]
  by_cases hi : 0 < c i <;> by_cases hj : 0 < c j <;> simp [hi,hj]

/-- A repeated coordinate requires coefficient at least two, not merely positivity. -/
theorem double_two_iff (c : Fin m → ℤ) (i : Fin m) :
    hits c (Sum.inr ⟨(i,i),le_rfl⟩) = 2 ↔ 2 ≤ c i := by
  change posHit (c i) + posHit (c i-unit i i) = 2 ↔ 2 ≤ c i
  rw [show unit i i = 1 by simp [unit]]
  constructor
  · intro hh
    by_contra! hn
    have hn' : ¬ 0 < c i-1 := by omega
    have hz : posHit (c i-1)=0 := if_neg hn'
    rw [hz,add_zero] at hh
    have hp := posHit_le (c i)
    omega
  · intro hh
    have h1 : 0 < c i := by omega
    have h2 : 0 < c i-1 := by omega
    have hA : posHit (c i)=1 := if_pos h1
    have hB : posHit (c i-1)=1 := if_pos h2
    rw [hA,hB]

/-- A one-hit sum must use at least one positive coordinate. -/
theorem sum_one_pos (c : Fin m → ℤ) (i j : Fin m) (h : i ≤ j)
    (hh : hits c (Sum.inr ⟨(i,j),h⟩) = 1) : 0 < c i ∨ 0 < c j := by
  by_contra! hn
  have hi : ¬ 0 < c i := by omega
  have hunit : 0 ≤ unit i j := by unfold unit; split <;> norm_num
  have h0 : ¬ 0 < (c-unit i) j := by
    change ¬ 0 < c j-unit i j
    omega
  change posHit (c i) + posHit ((c-unit i) j) = 1 at hh
  simp only [posHit,if_neg hi,if_neg h0] at hh
  omega

/-- Charge and the cancellation count are simultaneous restrictions on contributions. -/
def matched (c : Fin m → ℤ) (k : ℕ) : Finset (Target m) :=
  Finset.univ.filter (fun x => charge (code x) = charge c ∧ hits c x = k)

theorem mem_matched (c : Fin m → ℤ) (x : Target m) (k : ℕ) :
    x ∈ matched c k ↔ charge (code x) = charge c ∧ hits c x = k := by
  simp [matched]

private theorem mass_zero (c : Fin m → ℤ) (h : weight c = 10 ∨ charge c = 2) :
    freeTrialCoeff m (0-c) = 0 := by
  rcases h with hw|hc
  · apply trial_zero_of_weight
    have he : weight (0-c) = weight c := by simp [weight,Pi.neg_apply]
    omega
  · apply trial_zero_of_charge
    rw [charge_sub,show charge (0 : Fin m → ℤ) = 0 by simp [charge],hc]
    norm_num

private theorem coeff_zero_unmatched (c : Fin m → ℤ) (x : Target m)
    (h : charge (code x) ≠ charge c) : freeTrialCoeff m (code x-c) = 0 := by
  apply trial_zero_of_charge
  rw [charge_sub]
  omega

private theorem sum_indicator (c : Fin m → ℤ) (k : ℕ) (B : ℝ) :
    (∑ x : Target m, if x ∈ matched c k then B else 0) = (matched c k).card * B := by
  classical
  rw [← Finset.sum_filter]
  have he : (Finset.univ.filter (fun x : Target m => x ∈ matched c k)) = matched c k := by
    ext x; simp
  rw [he]
  simp

/-- A length-ten relation contributes only to fully cancelling, charge-matched targets. -/
theorem cost_ten (c : Fin m → ℤ) (hm : 0 < m) (hw : weight c = 10) :
    relationCost m c ≤ 2*((matched c 2).card:ℝ)*(28224/(m:ℝ)^4) := by
  classical
  let B : ℝ := 28224/(m:ℝ)^4
  have hb : 0 ≤ B := by dsimp [B]; positivity
  have hp (x : Target m) : |freeTrialCoeff m (code x-c)| ≤
      if x ∈ matched c 2 then B else 0 := by
    have hdist := residual_hits c x
    have hle := hits_le_two c x
    by_cases hc : charge (code x) = charge c
    · by_cases hk : hits c x = 2
      · have hx : x ∈ matched c 2 := (mem_matched c x 2).mpr ⟨hc,hk⟩
        rw [if_pos hx]
        exact trial_bound_eight _ hm (by omega)
      · have hx : x ∉ matched c 2 := fun e => hk ((mem_matched c x 2).mp e).2
        rw [if_neg hx,trial_zero_of_weight _ (by omega),abs_zero] <;> norm_num
    · have hx : x ∉ matched c 2 := fun e => hc ((mem_matched c x 2).mp e).1
      rw [if_neg hx,coeff_zero_unmatched c x hc,abs_zero] <;> norm_num
  have H := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hp x)
  rw [sum_indicator] at H
  unfold relationCost
  rw [mass_zero c (Or.inl hw),abs_zero,zero_add]
  change _ ≤ 2*((matched c 2).card:ℝ)*B
  linarith

/-- A length-eight, charge-two relation has zero mass term; its two-hit
and one-hit terms have residual weights six and eight, respectively. -/
theorem cost_eight (c : Fin m → ℤ) (hm : 0 < m) (hw : weight c = 8) (hc : charge c = 2) :
    relationCost m c ≤ 2*((matched c 2).card*(58464/(m:ℝ)^3) +
      (matched c 1).card*(28224/(m:ℝ)^4)) := by
  classical
  let B2 : ℝ := 58464/(m:ℝ)^3
  let B1 : ℝ := 28224/(m:ℝ)^4
  have hb2 : 0 ≤ B2 := by dsimp [B2]; positivity
  have hb1 : 0 ≤ B1 := by dsimp [B1]; positivity
  have hp (x : Target m) : |freeTrialCoeff m (code x-c)| ≤
      (if x ∈ matched c 2 then B2 else 0)+(if x ∈ matched c 1 then B1 else 0) := by
    have hdist := residual_hits c x
    have hle := hits_le_two c x
    by_cases hq : charge (code x) = charge c
    · by_cases h2 : hits c x = 2
      · have hx2 : x ∈ matched c 2 := (mem_matched c x 2).mpr ⟨hq,h2⟩
        have hx1 : x ∉ matched c 1 := fun e => by have he := (mem_matched c x 1).mp e; omega
        rw [if_pos hx2,if_neg hx1,add_zero]
        exact trial_bound_six _ hm (by omega)
      · by_cases h1 : hits c x = 1
        · have hx1 : x ∈ matched c 1 := (mem_matched c x 1).mpr ⟨hq,h1⟩
          have hx2 : x ∉ matched c 2 := fun e => h2 ((mem_matched c x 2).mp e).2
          rw [if_neg hx2,if_pos hx1,zero_add]
          exact trial_bound_eight _ hm (by omega)
        · have hx1 : x ∉ matched c 1 := fun e => h1 ((mem_matched c x 1).mp e).2
          have hx2 : x ∉ matched c 2 := fun e => h2 ((mem_matched c x 2).mp e).2
          rw [if_neg hx1,if_neg hx2,add_zero,trial_zero_of_weight _ (by omega),abs_zero] <;> norm_num
    · have hx1 : x ∉ matched c 1 := fun e => hq ((mem_matched c x 1).mp e).1
      have hx2 : x ∉ matched c 2 := fun e => hq ((mem_matched c x 2).mp e).1
      rw [if_neg hx1,if_neg hx2,add_zero,coeff_zero_unmatched c x hq,abs_zero] <;> norm_num
  have H := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hp x)
  rw [Finset.sum_add_distrib] at H
  simp only [sum_indicator] at H
  unfold relationCost
  rw [mass_zero c (Or.inr hc),abs_zero,zero_add]
  change _ ≤ 2*((matched c 2).card*B2+(matched c 1).card*B1)
  linarith

end PathUAM.TargetCancellation
#print axioms PathUAM.TargetCancellation.weight_sub_unit
#print axioms PathUAM.TargetCancellation.weight_add_unit
#print axioms PathUAM.TargetCancellation.hits_le_two
#print axioms PathUAM.TargetCancellation.residual_hits
#print axioms PathUAM.TargetCancellation.diff_two_iff
#print axioms PathUAM.TargetCancellation.sum_two_iff
#print axioms PathUAM.TargetCancellation.double_two_iff
#print axioms PathUAM.TargetCancellation.sum_one_pos
#print axioms PathUAM.TargetCancellation.mem_matched
#print axioms PathUAM.TargetCancellation.cost_ten
#print axioms PathUAM.TargetCancellation.cost_eight
