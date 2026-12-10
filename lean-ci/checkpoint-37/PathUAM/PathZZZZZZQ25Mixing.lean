import PathUAM.PathZZZZZZQ25
noncomputable section
open scoped BigOperators
namespace PathUAM.Q25
open OddMoments

private def firstRep : Fin 3 → Fin 12 := ![0,1,4]
private def secondRep (a b : Fin 3) : Fin 12 :=
  if a=b then (![3,2,9] : Fin 3 → Fin 12) b else firstRep b
private def across (a b : Fin 3) := (a=0 ∧ b=1) ∨ (a=1 ∧ b=0)
private instance (a b : Fin 3) : Decidable (across a b) := inferInstanceAs (Decidable ((a=0 ∧ b=1) ∨ _))
private def reindex (i j : Fin 12) := let s := Equiv.swap i (firstRep (label i))
  s.trans (Equiv.swap (s j) (secondRep (label i) (label j)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem reps (a b : Fin 3) :
    scaled (unit (firstRep a)-unit (secondRep a b)) =
    if across a b then -4553832 else -4582056 := by
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem differences (i j : Fin 12) (h : i<j) : scaled (unit i-unit j) =
    if across (label i) (label j) then -4553832 else -4582056 := by
  have table : ∀ i j : Fin 12, i<j →
      (∀ x, label (reindex i j x) = label x) ∧ reindex i j i = firstRep (label i) ∧
      reindex i j j = secondRep (label i) (label j) := by decide +kernel
  obtain ⟨pres,hi,hj⟩ := table i j h
  rw [scaled_relabel _ pres,hi,hj,reps]

private def exceptional : Target 12 → Bool
  | .inl p => decide (across (label p.val.1) (label p.val.2))
  | .inr _ => false

theorem exact_margin :
    (190919/36 : ℝ) - trialCoeff 12 0 -
      2 * ∑ x : Target 12, |(190919/36)*pathTarget 12 x - trialCoeff 12 (OddMoments.code x)| =
        677539/576 := by
  have err (x : Target 12) : |(190919/36)*pathTarget 12 x - trialCoeff 12 (OddMoments.code x)| =
      (49/36 : ℝ)*(if exceptional x then 1 else 0) := by
    rcases x with ⟨⟨i,j⟩,h⟩ | ⟨⟨i,j⟩,h⟩
    · change |(190919/36)*(-(1/(2*(12:ℝ)))) - trialCoeff 12 (unit i-unit j)| = _
      rw [trial_scaled,differences i j h]
      by_cases H : across (label i) (label j) <;> norm_num [exceptional,H]
    · change |(190919/36)*0 - trialCoeff 12 (unit i+unit j)| = _
      rw [ordinary_zero]; norm_num [exceptional]
  have hc : (Finset.univ.filter (fun x : Target 12 => exceptional x = true)).card = 25 := by decide +kernel
  simp_rw [err]
  rw [← Finset.mul_sum,Finset.sum_boole,hc,trial_scaled,scaled_mass]
  norm_num

attribute [local irreducible] OddMoments.trialCoeff OddMoments.code OddMoments.pathTarget
private theorem margin_pos (a b : ℝ) (h : a-b = 677539/576) : b<a := by linarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem uniform_twenty_four : Walk.UniformAverageMixing 24 := by
  let T : ℝ := 190919/36
  exact OddSpectrum.uniform_of_trial_budget 12 (by decide) T (by norm_num [T])
    (margin_pos (T - trialCoeff 12 0) (2 * ∑ x : Target 12, |T * pathTarget 12 x - trialCoeff 12 (OddMoments.code x)|) exact_margin)

end PathUAM.Q25
#print axioms PathUAM.Q25.differences
#print axioms PathUAM.Q25.exact_margin
#print axioms PathUAM.Q25.uniform_twenty_four



