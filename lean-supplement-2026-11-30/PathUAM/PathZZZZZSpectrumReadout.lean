import PathUAM.PathZSpectrum
import PathUAM.PathZZZZPolynomial

noncomputable section
open scoped BigOperators NNReal
namespace PathUAM.OddSpectrum
set_option maxHeartbeats 1200000
open Spectrum OddMoments
variable {m : ℕ}

private def evenMode (i : Fin m) : Fin (2*m) := ⟨2*i.val+1,by have := i.isLt; omega⟩
private theorem mode_cases (r : Fin (2*m)) : (∃ i, r = evenMode i) ∨ (∃ i, r=(evenMode i).rev) := by
  by_cases h : r.val%2=1
  · left; refine ⟨⟨r.val/2,by have := r.isLt; omega⟩,Fin.ext ?_⟩
    change r.val=2*(r.val/2)+1; omega
  · right
    have hr := r.isLt
    refine ⟨⟨r.rev.val/2,by have := r.rev.isLt; omega⟩,Fin.ext ?_⟩
    simp only [Fin.val_rev,evenMode]; omega

private theorem even_energy (i : Fin m) : value (evenMode i) = energy m i := by
  unfold value angle energy evenMode
  change 2*Real.cos ((((2*i.val+1+1:ℕ):ℝ)*Real.pi)/((2*m:ℕ)+1)) =
    2*Real.cos ((2*Real.pi/(2*m+1))*((i.val:ℝ)+1))
  push_cast
  rw [show (2*(i.val:ℝ)+1+1)*Real.pi/(2*(m:ℝ)+1) =
    (2*Real.pi/(2*m+1))*(i.val+1) by ring]

private theorem sign_even (i : Fin m) : signMode (evenMode i) = -1 := by
  simp [signMode,evenMode,pow_succ,pow_mul]
private theorem sign_odd (i : Fin m) : signMode (evenMode i).rev = 1 := by
  have h : (evenMode i).rev.val = 2*(m-1-i.val) := by
    simp only [Fin.val_rev,evenMode]; have := i.isLt; omega
  unfold signMode; rw [h,pow_mul]; norm_num

private theorem even_inj {i j : Fin m} : evenMode i = evenMode j ↔ i=j := by
  simp [evenMode,Fin.ext_iff]
private theorem even_ne_odd (i j : Fin m) : evenMode i ≠ (evenMode j).rev := by
  intro h
  have e := congrArg signMode h
  rw [sign_even,sign_odd] at e
  norm_num at e

private theorem value_rev (r : Fin (2*m)) : value r.rev = -value r := by
  simp [value,angle_rev,Real.cos_pi_sub]

/-- Sufficient odd-path moments, with the same finite law for every matrix entry. -/
theorem uniform_of_odd_moments (k : ℕ) (t : Fin k → ℝ) (w : Fin k → ℝ≥0)
    (hm : ∑ a, w a = 1) (hy : ∀ x : Target m, ∑ a, (w a : ℝ) *
      Real.cos (t a * Phase.freq (energy m) (code x)) = pathTarget m x) :
    Walk.UniformAverageMixing (2*m) := by
  let L (u : ℝ) := ∑ a, (w a : ℝ) * Real.cos (t a*u)
  have hz : L 0 = 1 := by simpa [L] using (show ∑ a, (w a : ℝ) = 1 by exact_mod_cast hm)
  have neg (u : ℝ) : L (-u) = L u := by simp [L]
  have diff (i j : Fin m) (h : i<j) : L (energy m i-energy m j) = -(1/(2*(m:ℝ))) := by
    have H := hy (.inl ⟨(i,j),h⟩)
    simpa [L,pathTarget,OddMoments.code,Phase.freq,unit,sub_mul,Finset.sum_sub_distrib,ite_mul] using H
  have plus (i j : Fin m) (h : i≤j) : L (energy m i+energy m j) = 0 := by
    have H := hy (.inr ⟨(i,j),h⟩)
    simpa [L,pathTarget,OddMoments.code,Phase.freq,unit,add_mul,Finset.sum_add_distrib,ite_mul] using H
  have d (i j : Fin m) : L (energy m i-energy m j) = if i=j then 1 else -(1/(2*(m:ℝ))) := by
    rcases lt_trichotomy i j with h|h|h
    · simp [h.ne,diff i j h]
    · simp [h,hz]
    · rw [← neg,neg_sub,diff j i h,if_neg h.ne.symm]
  have p (i j : Fin m) : L (energy m i+energy m j)=0 := by
    rcases le_total i j with h|h
    · exact plus i j h
    · rw [add_comm]; exact plus j i h
  have pn (i j : Fin m) : L (-energy m i-energy m j)=0 := by
    rw [show -energy m i-energy m j = -(energy m i+energy m j) by ring,neg,p]
  have dn (i j : Fin m) : L (-energy m i+energy m j) =
      if i=j then 1 else -(1/(2*(m:ℝ))) := by
    rw [show -energy m i+energy m j = -(energy m i-energy m j) by ring,neg,d]
  apply uniform_of_gap_moments k t w hm
  intro r s
  change L (value r-value s) = _
  rcases mode_cases r with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases mode_cases s with ⟨j,rfl⟩|⟨j,rfl⟩
  all_goals have hmpos : 0 < (m:ℝ) := by exact_mod_cast (Nat.zero_le i.val |>.trans_lt i.isLt)
  all_goals simp only [value_rev,even_energy,sub_neg_eq_add, targetGram,delta,
    sign_even,sign_odd,even_inj,Fin.rev_inj,even_ne_odd,Ne.symm (even_ne_odd j i),ite_false,
    Nat.cast_mul,Nat.cast_ofNat,p,d,pn,dn]


  all_goals try split_ifs
  all_goals field_simp <;> ring

theorem five_seven_uniform (m : ℕ) (h : m=2 ∨ m=3) : Walk.UniformAverageMixing (2*m) := by
  obtain ⟨k,t,w,hm,hy⟩ := five_seven_time_moments m h
  exact uniform_of_odd_moments k t w hm hy

theorem uniform_of_trial_budget (m : ℕ) (h3 : ¬ 3 ∣ 2*m+1) (T : ℝ) (hT : 0<T)
    (gap : 2 * ∑ x, |T * pathTarget m x - trialCoeff m (code x)| < T - trialCoeff m 0) :
    Walk.UniformAverageMixing (2*m) := by
  obtain ⟨k,t,w,hm,hy⟩ := path_moments_of_trial_budget m h3 T hT gap
  exact uniform_of_odd_moments k t w hm hy

end PathUAM.OddSpectrum
#print axioms PathUAM.OddSpectrum.uniform_of_odd_moments
#print axioms PathUAM.OddSpectrum.five_seven_uniform
#print axioms PathUAM.OddSpectrum.uniform_of_trial_budget
